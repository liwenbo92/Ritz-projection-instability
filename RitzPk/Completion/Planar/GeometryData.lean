import RitzPk.Interface.PhysicalCapCells
import RitzPk.Response.OrderedTree
import RitzPk.Seeds.PlanarGeometry
import RitzPk.Seeds.PlanarTraceLinear
import RitzPk.Seeds.PhysicalTraceSection

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators

structure Parameters where
  u : ℝ
  eta : ℝ
  zeta : ℝ
  epsilon : ℝ

structure Positive (alpha : ℝ) (p : Parameters) : Prop where
  alpha_pos : 0 < alpha
  alpha_lt : alpha < 2/3
  u_pos : 0 < p.u
  u_lt : p.u < 1/8
  eta_pos : 0 < p.eta
  eta_lt : p.eta < 1/100
  zeta_pos : 0 < p.zeta
  zeta_lt : p.zeta < 1
  epsilon_pos : 0 < p.epsilon
  epsilon_lt : p.epsilon < 1
  star_margin : 0 < 2/3-alpha-(2/3)*(1-alpha)*p.eta

def ofPoint (x : RitzPk.PlanarGeometry.Point) : E 2 := WithLp.toLp 2 ![x.1,x.2]

def frameTriangle (alpha : ℝ) (p : Parameters) (i : Fin 18) : Set (E 2) :=
  convexHull ℝ (range (fun j : Fin 3 => ofPoint
    (RitzPk.PlanarGeometry.frameVertices alpha p.u p.eta p.zeta p.epsilon
      (RitzPk.PlanarGeometry.frameFaces i j))))

def capTriangle (p : Parameters) (i : Fin 2) : Set (E 2) :=
  convexHull ℝ (range (fun j : Fin 3 => ofPoint
    (RitzPk.PlanarGeometry.parent p.u (RitzPk.PlanarGeometry.parentCapFaces i j))))

/-- F:r→v, U:r→a, V:p→a, B:v→p, all on the original unsplit edges. -/
def edgeVertices : Fin 4 → Fin 2 → Fin 4 := ![![1,2],![1,0],![3,0],![2,3]]

def edgePoint (p : Parameters) (e : Fin 4) (t : ℝ) : E 2 :=
  (1-t) • ofPoint (RitzPk.PlanarGeometry.parent p.u (edgeVertices e 0)) +
    t • ofPoint (RitzPk.PlanarGeometry.parent p.u (edgeVertices e 1))

/-- Geometric realization at the *same* four positive width parameters. -/
structure PhysicalModel (alpha : ℝ) (p : Parameters) where
  positive : Positive alpha p
  geometry : PhysicalFrameGeometry 2
  traceGeometry : geometry.TraceGeometry
  childIndex : Fin 2 ≃ Fin geometry.count
  frameIndex : Fin 18 ≃ geometry.Cell
  frameCells_eq : ∀ i, geometry.cells (frameIndex i) = frameTriangle alpha p i
  capIndex : Fin 2 ≃ geometry.CapCell
  capCells_eq : ∀ i, geometry.capCells (capIndex i) = capTriangle p i
  collarIndex : Fin 7 ≃ simplicialTopCells geometry.collarMesh.complex
  parent_eq : (geometry.parent : Set (E 2)) = interior (⋃ i, capTriangle p i)
  central_ratio : (geometry.child (childIndex 0)).ratio =
    RitzPk.PlanarGeometry.ratioCentral p.epsilon
  receiver_ratio : (geometry.child (childIndex 1)).ratio =
    RitzPk.PlanarGeometry.ratioReceiver alpha p.u p.eta p.zeta p.epsilon
  central_vertices : ∀ i, (geometry.child (childIndex 0)).apply
      (ofPoint (RitzPk.PlanarGeometry.parent p.u i)) =
    ofPoint (RitzPk.PlanarGeometry.centralChild alpha p.u p.eta p.epsilon i)
  receiver_vertices : ∀ i, (geometry.child (childIndex 1)).apply
      (ofPoint (RitzPk.PlanarGeometry.parent p.u i)) =
    ofPoint (RitzPk.PlanarGeometry.placement alpha p.u p.eta p.epsilon
      (RitzPk.PlanarGeometry.receiverChild p.u p.eta p.zeta i))
  edge_mem : ∀ e t, t ∈ Icc (0:ℝ) 1 → edgePoint p e t ∈ geometry.Boundary
  edge_cover : ∀ x : geometry.Boundary, ∃ e t,
    t ∈ Icc (0:ℝ) 1 ∧ edgePoint p e t = x.val
  anchor_eq : traceGeometry.anchor.val = edgePoint p 0 alpha
  compactCells : ∀ i : geometry.Cell, IsCompact (geometry.cells i)
  capConnected : ∀ i j : geometry.CapCell, Relation.ReflTransGen
    (fun i j => ∃ x, x ∈ geometry.capCells i ∧ x ∈ geometry.capCells j) i j
  facetConnected : ∀ i j : geometry.Cell, Relation.ReflTransGen
    (fun i j => ∃ e : Finset (E 2), e ∈ geometry.frameMesh.complex.faces ∧
      e.card = 2 ∧ e ⊆ i.val ∧ e ⊆ j.val ∧
      (convexHull ℝ (e : Set (E 2)) \ (e : Set (E 2))) ⊆ (geometry.frame : Set (E 2))) i j
  outerVertices : Fin 3 → E 2
  outerIndependent : AffineIndependent ℝ outerVertices
  outerHull : closure (geometry.outer : Set (E 2)) = convexHull ℝ (range outerVertices)
  outerActual : (geometry.outer : Set (E 2)) = interior (closure (geometry.outer : Set (E 2)))

/-- A nested positive window records the order eta, then zeta, then epsilon.
The numerical endpoints may depend on all previously frozen parameters. -/
structure OrderedWindow (alpha u : ℝ) where
  etaMax : ℝ
  etaMax_pos : 0 < etaMax
  zetaMax : ℝ → ℝ
  zetaMax_pos : ∀ eta, 0 < eta → eta < etaMax → 0 < zetaMax eta
  epsilonMax : ℝ → ℝ → ℝ
  epsilonMax_pos : ∀ eta zeta, 0 < eta → eta < etaMax →
    0 < zeta → zeta < zetaMax eta → 0 < epsilonMax eta zeta

def OrderedWindow.Contains {alpha u : ℝ} (W : OrderedWindow alpha u) (p : Parameters) : Prop :=
  p.u = u ∧ 0 < p.eta ∧ p.eta < W.etaMax ∧
    0 < p.zeta ∧ p.zeta < W.zetaMax p.eta ∧
    0 < p.epsilon ∧ p.epsilon < W.epsilonMax p.eta p.zeta

namespace PhysicalModel
variable {alpha : ℝ} {p : Parameters} (R : PhysicalModel alpha p)

private theorem finite_submodule {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (U : Submodule ℝ V) : FiniteDimensional ℝ U := by
  infer_instance

instance gaugeFinite (k : ℕ) : FiniteDimensional ℝ (R.geometry.Gauge R.traceGeometry k) := by
  letI := matchedLocalPk_finiteDimensional (fun _ : R.geometry.Cell => k) R.geometry.cells
  exact finite_submodule (V := R.geometry.Fields k) (R.geometry.Gauge R.traceGeometry k)

instance traceFinite (k : ℕ) : FiniteDimensional ℝ (R.geometry.Trace R.traceGeometry k) := by
  unfold PhysicalFrameGeometry.Trace
  infer_instance

def response (k : ℕ) (hk : 0 < k) := R.geometry.responseFrame R.traceGeometry k
  R.compactCells (R.geometry.fullTraceGateFromMesh R.traceGeometry k hk)

def signs (k : ℕ) (i : Fin R.geometry.count) : ℝ :=
  if R.childIndex.symm i = 0 then 1 else (-1:ℝ)^(k+1)

@[simp] theorem signs_central (k : ℕ) : R.signs k (R.childIndex 0) = 1 := by
  simp [signs]

@[simp] theorem abs_signs (k : ℕ) (i : Fin R.geometry.count) : |R.signs k i| = 1 := by
  unfold signs
  split_ifs <;> simp [abs_pow]

theorem sign_normalized (k : ℕ) : ∃ i, |R.signs k i| = 1 :=
  ⟨R.childIndex 0,R.abs_signs k _⟩

theorem derivative_gate (k : ℕ) :
    (∑ i, (R.geometry.child i).ratio^(2-2)*|R.signs k i| * (R.geometry.child i).ratio) ≤ 1 := by
  have he : (∑ i : Fin R.geometry.count, (R.geometry.child i).ratio) =
      (R.geometry.child (R.childIndex 0)).ratio+(R.geometry.child (R.childIndex 1)).ratio := by
    calc
      _ = ∑ j : Fin 2, (R.geometry.child (R.childIndex j)).ratio := by
        apply Fintype.sum_equiv R.childIndex.symm
        intro i
        simp
      _ = _ := by simp [Fin.sum_univ_succ]
  simp only [Nat.sub_self,pow_zero,one_mul,R.abs_signs,mul_one]
  rw [he,R.central_ratio,R.receiver_ratio]
  exact (RitzPk.PlanarGeometry.ratio_sum_lt_one alpha p.u p.eta p.zeta p.epsilon
    R.positive.alpha_pos (by linarith [R.positive.alpha_lt])
    R.positive.u_pos R.positive.u_lt R.positive.eta_pos
    (by linarith [R.positive.eta_lt]) R.positive.zeta_pos R.positive.zeta_lt
    R.positive.epsilon_pos R.positive.epsilon_lt).2.2.le

/-- The aggregate is computed from the attained physical stationary response. -/
def aggregate (k : ℕ) (hk : 0 < k) : Module.End ℝ (R.geometry.Trace R.traceGeometry k) :=
  childSum ((R.response k hk).transfer (R.response k hk).stationaryResponse)
    (fun i => (R.response k hk).weight i * R.signs k i)

end PhysicalModel
/-- Exactly the nested windows needed after selecting a sufficiently small
center. Later widths may depend on every earlier positive parameter.
This is an internal geometric feasibility predicate, not an extra public
assumption on the target domain or its mesh family. -/
structure GeometryCenter (alpha : ℝ) : Prop where
  positive : 0 < alpha
  small : alpha < 1/3
  windows : ∃ U : ℝ, 0 < U ∧ U ≤ 1/8 ∧
    ∀ u, 0 < u → u < U →
      ∃ H : ℝ, 0 < H ∧ ∀ eta, 0 < eta → eta < H →
        ∃ Z : ℝ, 0 < Z ∧ ∀ zeta, 0 < zeta → zeta < Z →
          ∃ B : ℝ, 0 < B ∧ ∀ epsilon, 0 < epsilon → epsilon < B →
            Nonempty (PhysicalModel alpha ⟨u, eta, zeta, epsilon⟩)

end RitzPk.Completion.Planar
