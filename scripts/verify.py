"""Check the import closure, axioms and kernel replay of the RitzV09 library."""
import argparse
import concurrent.futures as futures
from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LIBS = ("Ritz71", "RitzMain", "RitzPk", "V09Audit")
WORK = ROOT / ".verify"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def sources():
    files = [Path("RitzV09.lean")]
    for lib in LIBS:
        files.extend(sorted(Path(lib).rglob("*.lean")))
    paths = {".".join(f.with_suffix("").parts): f for f in files}
    graph = {}
    for name, f in paths.items():
        imports = re.findall(r"^\s*(?:public\s+)?import\s+([\w.]+)", f.read_text(encoding="utf8"), re.M)
        local = {m for m in imports if m.split(".")[0] in LIBS}
        require(local <= paths.keys(), f"Missing imports in {name} {local - paths.keys()}")
        graph[name] = local
    reachable, stack = set(), ["RitzV09"]
    while stack:
        module = stack.pop()
        if module not in reachable:
            reachable.add(module)
            stack.extend(graph[module])
    require(reachable == paths.keys(), f"Unreachable modules {paths.keys() - reachable}")
    return paths, graph


def build(paths, graph, objects, jobs):
    order = TopologicalSorter(graph)
    order.prepare()
    count = 0

    def compile_one(m):
        target = objects / paths[m].with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        log = WORK / (m + ".log")
        with log.open("wb") as out:
            result = subprocess.run(["lean", "-j1", "-t0", "-o", target, paths[m]],
                                    stdout=out, stderr=subprocess.STDOUT)
        require(result.returncode == 0 and target.is_file(), f"Compilation failed, see {log}")

    pending = {}
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while order.is_active():
            for module in order.get_ready():
                pending[pool.submit(compile_one, module)] = module
            for task in futures.wait(pending, return_when=futures.FIRST_COMPLETED).done:
                task.result()
                order.done(pending.pop(task))
                count += 1
                if count % 50 == 0 or count == len(paths):
                    print(f"Built {count}/{len(paths)}", flush=True)


def verify(modules, graph):
    check = Path("scripts/Check.lean")
    names = re.findall(r"^#print axioms (\S+)", check.read_text(encoding="utf8"), re.M)
    report = subprocess.check_output(["lean", "-j1", "-t0", check], text=True)
    (WORK / "axioms.log").write_text(report, encoding="utf8")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in names:
        match = re.search(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", report)
        independent = f"'{name}' does not depend on any axioms" in report
        require(independent or (match and {a.strip() for a in match[1].split(",")} <= allowed),
                f"Check the axioms of {name} in .verify/axioms.log")
    linked = set(re.findall(r"\[`([^`]+)`\]\([^)]*#L\d+\)", Path("RESULTS.md").read_text(encoding="utf8")))
    require(linked and len(names) == len(linked) and set(names) == linked,
            "Check.lean and RESULTS.md cover different declarations")
    print(f"Checked axioms of {len(names)} declarations", flush=True)
    listing = WORK / "modules.txt"
    listing.write_text("".join(m + "\n" for m in modules), encoding="utf8")
    log = WORK / "replay.log"
    with log.open("wb") as out:
        subprocess.run(["lean", "-j1", "-t0", "--run", "scripts/Replay.lean", listing],
                       stdout=out, check=True)
    lines = log.read_text(encoding="utf8").splitlines()
    edges = {}
    for line in lines:
        if line.startswith("EDGES\t"):
            _, name, imports = line.split("\t")
            edges[name] = set(imports.split())
    for name, expected in graph.items():
        require(edges.get(name) == expected, f"Object imports differ from source in {name}")
    done = [line.split("\t")[1] for line in lines if line.startswith("DONE\t")]
    require(done == modules, "Incomplete or out-of-order kernel replay")
    require(lines[-1].startswith(f"COUNTS\t{len(modules)}\t"), "Missing final counts")
    print(lines[-1])
    print(f"PASS — {len(modules)} modules replayed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", action="store_true", help="compile all project sources in a new .verify directory")
    parser.add_argument("--jobs", type=int, default=2, help="parallel compilers with --build")
    args = parser.parse_args()
    os.chdir(ROOT)
    require(args.jobs > 0, "Use at least one job")
    require("LEAN_PATH" in os.environ, "Use lake env python3 scripts/verify.py")
    paths, graph = sources()
    modules = list(TopologicalSorter(graph).static_order())
    objects = WORK / "objects" if args.build else ROOT / ".lake/build/lib/lean"
    if args.build:
        require(not objects.exists(), "Use a new checkout or move .verify/objects aside first")
    WORK.mkdir(exist_ok=True)
    # Exclude all local search paths except the designated object directory.
    packages = {p.resolve() for p in (ROOT / ".lake/packages").iterdir() if p.is_dir()}
    external = [p for p in os.environ["LEAN_PATH"].split(os.pathsep)
                if p and any(Path(p).resolve().is_relative_to(pkg) for pkg in packages)]
    require(external, "No packages found, run from the root with lake env")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(objects)] + external)
    os.environ.pop("LEAN_SRC_PATH", None)
    os.environ["LEAN_NUM_THREADS"] = "1"
    print(f"Source closure contains {len(paths)} modules", flush=True)
    if args.build:
        build(paths, graph, objects, args.jobs)
    for name, path in paths.items():
        require((objects / path.with_suffix(".olean")).is_file(), f"Missing object for {name}")
    verify(modules, graph)


if __name__ == "__main__":
    main()
