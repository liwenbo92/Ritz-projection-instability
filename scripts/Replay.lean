import Lean.CoreM
import Lean.Replay

/-!
# Replay the complete project, one module at a time

Build a second environment containing only the external imports. Add
every safe local declaration using the same kernel replay routine used
by leanchecker. The caller checks the module order against the source tree.
-/
open Lean

def logRecord (msg : String) : IO Unit := do
  let f ← IO.getStdout
  f.putStrLn msg
  f.flush

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "expected a module list"
  initSearchPath (← findSysroot)
  let order ← IO.FS.lines file
  let names := order.foldl (fun S t => S.insert t.toName) ({} : NameSet)
  unless names.size == order.size do throw <| IO.userError "duplicate name"
  let localModule := fun n : Name => names.contains n
  let project := fun n : Name => [`Ritz71,`RitzMain,`RitzPk,`V09Audit,`RitzV09].contains n.getRoot
  let mut dataset : Array (Name × ModuleData) := #[]
  for label in order do
    let m := label.toName
    unless localModule m do throw <| IO.userError s!"invalid module {label}"
    let p ← findOLean m
    if (← (OLeanLevel.server.adjustFileName p).pathExists) ||
       (← (OLeanLevel.private.adjustFileName p).pathExists) then
      throw <| IO.userError s!"unexpected split module {label}"
    let (md, _) ← readModuleData p
    let deps := md.imports.toList.filterMap fun i =>
      if project i.module then some i.module.toString else none
    logRecord s!"EDGES\t{m}\t{String.intercalate " " deps}"
    dataset := dataset.push (m,md)
  let mut external : Array Import := #[]
  let mut seen : NameSet := {}
  for (m,data) in dataset do
    if localModule m then
      for imp in data.imports do
        if project imp.module && !localModule imp.module then
          throw <| IO.userError s!"missing project module {imp.module}"
        if !localModule imp.module && !seen.contains imp.module then
          external := external.push {module := imp.module}
          seen := seen.insert imp.module
  if external.isEmpty then throw <| IO.userError "no external imports"
  for imp in external do
    logRecord s!"IMPORT\t{imp.module}"
  let mut checked ← importModules external {}
  for m in checked.header.moduleNames do
    if localModule m || project m then
      throw <| IO.userError s!"unexpected project import {m}"
  logRecord s!"BASE\t{checked.header.moduleNames.size}"
  let mut modules := 0
  let mut constants := 0
  let mut already := 0
  let mut helpers : NameSet := {}
  let mut helperCount := 0
  let mut complete : NameSet := {}
  for (m,data) in dataset do
    if localModule m then
      for imp in data.imports do
        if localModule imp.module && !complete.contains imp.module then
          throw <| IO.userError s!"out of order: {m}, dependency {imp.module}"
      let start ← IO.monoMsNow
      logRecord s!"START\t{m}\t{data.constants.size}"
      let mut duplicates : Array TheoremVal := #[]
      let mut added : Std.HashMap Name ConstantInfo := {}
      for ci in data.constants do
        if ci.isUnsafe || (ci matches .axiomInfo _) then
          throw <| IO.userError s!"unacceptable declaration {ci.name}"
        -- The structural recursion compiler emits partial code-generation
        -- helpers. They are absent from the logical replay environment.
        if ci.isPartial then
          if !(ci matches .defnInfo _) || !ci.name.toString.endsWith "._unsafe_rec" then
            throw <| IO.userError s!"unexpected partial declaration {ci.name}"
          if (checked.toKernelEnv.find? ci.name).isSome then
            throw <| IO.userError s!"partial helper already present {ci.name}"
          logRecord s!"CODEGEN\t{m}\t{ci.name}"
          helpers := helpers.insert ci.name
          helperCount := helperCount + 1
          continue
        if added.contains ci.name then throw <| IO.userError s!"duplicate local entry {ci.name}"
        if (checked.toKernelEnv.find? ci.name).isSome then
          let .thmInfo info := ci | throw <| IO.userError "non-theorem collision"
          let some (.thmInfo old) := checked.toKernelEnv.find? ci.name
            | throw <| IO.userError "non-theorem target"
          unless old.type == info.type && old.levelParams == info.levelParams &&
              old.all == info.all && info.all == [info.name] do
            throw <| IO.userError s!"different repeated statement {ci.name}"
          if ci.getUsedConstantsAsSet.contains ci.name then
            throw <| IO.userError s!"cyclic duplicate {ci.name}"
          duplicates := duplicates.push info
          already := already + 1
          logRecord s!"REPEATED\t{m}\t{ci.name}"
        added := added.insert ci.name ci
      checked ← checked.replay added
      for info in duplicates do
        let fresh := info.name ++ `auditFreshProof
        if (checked.toKernelEnv.find? fresh).isSome then
          throw <| IO.userError s!"not fresh {fresh}"
        let ci := ConstantInfo.thmInfo { info with name := fresh, all := [fresh] }
        let test ← checked.replay (({} : Std.HashMap Name ConstantInfo).insert fresh ci)
        let some (.thmInfo res) := test.toKernelEnv.find? fresh
          | throw <| IO.userError s!"missing fresh proof {fresh}"
        unless res.type == info.type && res.value == info.value do
          throw <| IO.userError s!"fresh proof changed {fresh}"
        logRecord s!"PROVED_AGAIN\t{m}\t{info.name}"
      for ci in data.constants do
        if ci.isPartial then continue
        for n in ci.getUsedConstantsAsSet do
          if n == `sorryAx || n == `Lean.ofReduceBool || n == `Lean.ofReduceNat then
            throw <| IO.userError s!"untrusted dependency {ci.name} on {n}"
          if helpers.contains n then
            throw <| IO.userError s!"logical dependency on partial helper {ci.name} to {n}"
        let some c := checked.toKernelEnv.find? ci.name
          | throw <| IO.userError s!"missing {ci.name} after replay"
        if c.type != ci.type || c.levelParams != ci.levelParams then
          throw <| IO.userError s!"changed type for {ci.name}"
      modules := modules + 1
      constants := constants + data.constants.size
      complete := complete.insert m
      logRecord s!"DONE\t{m}\t{data.constants.size}\t{(← IO.monoMsNow) - start}"
  if constants == 0 then throw <| IO.userError "no checked declarations"
  for n in helpers do
    if (checked.toKernelEnv.find? n).isSome then throw <| IO.userError s!"introduced {n}"
  unless modules == order.size do throw <| IO.userError "incomplete replay"
  logRecord s!"COUNTS\t{modules}\t{constants}\t{already}\t{helperCount}"
