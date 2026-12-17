import RitzPk.Interface.PhysicalCap
import RitzPk.Response.FullCapTree

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set

variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ)

noncomputable instance frameFieldsFiniteDimensional : FiniteDimensional ℝ (G.Fields k) :=
  matchedLocalPk_finiteDimensional (fun _ : G.Cell => k) G.cells

private theorem finiteFrameSubmodule {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (U : Submodule ℝ V) : FiniteDimensional ℝ U := by infer_instance

noncomputable instance frameGaugeFiniteDimensional : FiniteDimensional ℝ (G.Gauge g k) := by
  exact finiteFrameSubmodule (V := G.Fields k) (G.Gauge g k)

noncomputable instance frameTraceFiniteDimensional : FiniteDimensional ℝ (G.Trace g k) := by
  unfold Trace
  infer_instance

def meshResponseFrame (hk : 0 < k) :
    ResponseFrame (G.Gauge g k) (G.Trace g k) (Fin G.count) :=
  G.responseFrame g k (fun i => simplicialTopCellHull_isCompact G.frameMesh.complex i)
    (G.fullTraceGateFromMesh g k hk)

abbrev PhysicalCapTree (n : ℕ) :=
  TreeField (G.Gauge g k) (G.CapGauge g k) (Fin G.count) n

variable (hk : 0 < k)
  (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
    (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)

abbrev ordinaryCapAction : RealAction (G.CapGauge g k) :=
  G.capEnergy g k G.capCells_compact

def ordinaryCapLift : G.Trace g k →ₗ[ℝ] G.CapGauge g k :=
  G.capLift g k hk G.capCells_compact G.capCells_interior_nonempty hconn

def ordinaryCapResponse : RealAction (G.Trace g k) :=
  G.capResponse g k hk G.capCells_compact G.capCells_interior_nonempty hconn

theorem ordinaryCapLift_trace (x : G.Trace g k) :
    G.capRoot g k hk (G.ordinaryCapLift g k hk hconn x) = x :=
  G.capLift_trace g k hk G.capCells_compact G.capCells_interior_nonempty hconn x

theorem ordinaryCapLift_stationary (x : G.Trace g k) (v : G.CapGauge g k)
    (hv : G.capRoot g k hk v = 0) :
    G.ordinaryCapAction g k (G.ordinaryCapLift g k hk hconn x) v = 0 :=
  G.capLift_orthogonal g k hk G.capCells_compact G.capCells_interior_nonempty hconn x ⟨v,hv⟩

/-- Every legal field can still contain every full cap-kernel mode. -/
def physicalCapTreeSplit (n : ℕ) :
    G.PhysicalCapTree g k n ≃
      TreeField (G.Gauge g k) (G.Trace g k) (Fin G.count) n ×
        TreeLeaves (G.CapKernel g k hk) (Fin G.count) n :=
  ResponseFrame.fullTreeSplitEquiv (G.capRoot g k hk)
    (G.ordinaryCapLift g k hk hconn) (G.ordinaryCapLift_trace g k hk hconn) n

def ordinaryCapTree (n : ℕ) (x : G.Trace g k) : G.PhysicalCapTree g k n :=
  (G.meshResponseFrame g k hk).fullTreeMinimizer (G.ordinaryCapAction g k)
    (G.capEnergy_psd g k G.capCells_compact) (G.ordinaryCapLift g k hk hconn) n x

theorem ordinaryCapTree_legal (n : ℕ) (x : G.Trace g k) :
    (G.meshResponseFrame g k hk).fullTreeLegal (G.capRoot g k hk)
      (G.ordinaryCapTree g k hk hconn n x) :=
  (G.meshResponseFrame g k hk).fullTreeMinimizer_legal _ _ _ _
    (G.ordinaryCapLift_trace g k hk hconn) n x

theorem ordinaryCapTree_root (n : ℕ) (x : G.Trace g k) :
    (G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk)
      (G.ordinaryCapTree g k hk hconn n x) = x :=
  (G.meshResponseFrame g k hk).fullTreeMinimizer_root _ _ _ _
    (G.ordinaryCapLift_trace g k hk hconn) n x

theorem ordinaryCapTree_energy (n : ℕ) (x : G.Trace g k) :
    (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k)
        (G.ordinaryCapTree g k hk hconn n x) (G.ordinaryCapTree g k hk hconn n x) =
      ((G.meshResponseFrame g k hk).responseIter (G.ordinaryCapResponse g k hk hconn)
        (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) n).val x x :=
  (G.meshResponseFrame g k hk).fullTreeMinimizer_energy _ _ _ n x

/-- Arbitrary full cap probes are allowed in the selected-dual pairing.
Their terminal kernel contribution vanishes by the constructed cap Euler
equation; no zero-flux boundary premise appears. -/
theorem ordinaryCapTree_pairing (n : ℕ) (x : G.Trace g k)
    (v : G.PhysicalCapTree g k n)
    (hv : (G.meshResponseFrame g k hk).fullTreeLegal (G.capRoot g k hk) v) :
    (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k)
        (G.ordinaryCapTree g k hk hconn n x) v =
      ((G.meshResponseFrame g k hk).responseIter (G.ordinaryCapResponse g k hk hconn)
        (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) n).val
          x ((G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk) v) :=
  (G.meshResponseFrame g k hk).fullTreeMinimizer_pairing _
    (G.capEnergy_symm g k G.capCells_compact) _ _ _
    (G.ordinaryCapLift_trace g k hk hconn)
    (G.ordinaryCapLift_stationary g k hk hconn) x v hv

theorem ordinaryCapTree_minimizes (n : ℕ) (x : G.Trace g k)
    (v : G.PhysicalCapTree g k n)
    (hv : (G.meshResponseFrame g k hk).fullTreeLegal (G.capRoot g k hk) v)
    (hr : (G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk) v = x) :
    (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k)
        (G.ordinaryCapTree g k hk hconn n x) (G.ordinaryCapTree g k hk hconn n x) ≤
      (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k) v v :=
  (G.meshResponseFrame g k hk).fullTreeMinimizer_minimizes _
    (G.capEnergy_symm g k G.capCells_compact) _ _ _
    (G.ordinaryCapLift_trace g k hk hconn)
    (G.ordinaryCapLift_stationary g k hk hconn) n x v hv hr

theorem ordinaryCapTree_energy_upper (n : ℕ) (hn : 0 < n) (x : G.Trace g k) :
    (G.meshResponseFrame g k hk).fullTreePair (G.ordinaryCapAction g k)
        (G.ordinaryCapTree g k hk hconn n x) (G.ordinaryCapTree g k hk hconn n x) ≤
      (G.meshResponseFrame g k hk).upper x x :=
  (G.meshResponseFrame g k hk).fullTreeMinimizer_energy_upper _
    (G.capEnergy_symm g k G.capCells_compact) _ _ n hn x

end PhysicalFrameGeometry
end RitzPk
