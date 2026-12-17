import RitzPk.ReviewV9Mixed
import RitzPk.Geometry.StationaryPhysicalFields
import RitzPk.Certificates.PhysicalFreeReaction
import RitzPk.Completion.Core.CoupledCapComparison
import RitzPk.Response.RelativeConvergence
noncomputable section
set_option autoImplicit false
namespace RitzPk.PhysicalFrameGeometry
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology

/-- Neither optimality of the second extension nor control of either
    depth-dependent constant is required for the off-diagonal limit. -/
theorem arbitrary_second_v09 {d : ℕ} (G : PhysicalFrameGeometry d) (g : G.TraceGeometry)
    (k : ℕ) (hk : 0 < k) (hd : 2 ≤ d)
    (conn : ∀ i j : G.CapCell, Relation.ReflTransGen
      (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)
    (x y : G.Trace g k) (a b : ℕ → ℝ)
    (p : ∀ n, meshMatchedPk (G.finiteCore n).val k)
    (h : ∀ n z, G.coreRawTrace (G.finiteCore n) k (p n) z = y.val z + b n) :
    let F := G.meshResponseFrame g k hk
    let A := G.ordinaryCapResponse g k hk conn
    let hp := G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty conn
    let B := fun n => meshFieldEnergy (G.finiteCore n).val k
      (G.ordinaryCapCoreField g k hk conn n x (a n)) (p n)
    (∀ n, B n = (F.responseIter A hp n).val x y) ∧
      Tendsto B atTop (𝓝 (F.stationaryResponse.S x y)) := by
  intro F A hp B
  have hb (n : ℕ) : B n = (F.responseIter A hp n).val x y := by
    have he : G.coreReadRoot g k hk n (p n) = y := by
      apply Subtype.ext
      funext z
      rw [G.coreReadRoot_value,h,h,G.trace_anchor_zero]
      ring
    exact (G.ordinaryCapCoreField_pairing g k hk conn hd n x (a n) (p n)).trans
      (congrArg ((F.responseIter A hp n).val x) he)
  have hs := G.capResponse_symm g k hk G.capCells_compact G.capCells_interior_nonempty conn
  have ht := Completion.Caps.responseIter_tendsto F F.stationaryResponse A hs hp
  refine ⟨hb,?_⟩
  rw [action_polarization _ F.stationaryResponse.symm x y]
  apply (((ht (x+y)).sub (ht (x-y))).div_const 4).congr'
  exact Eventually.of_forall fun n => ((hb n).trans
    (action_polarization _ (F.responseIter_symm A hp hs n) x y)).symm

end RitzPk.PhysicalFrameGeometry
