import RitzPk.Geometry.StationaryPhysicalFields
import RitzPk.Certificates.PhysicalFreeReaction
import RitzPk.Completion.Core.CoupledCapComparison
import RitzPk.Response.RelativeConvergence
noncomputable section
set_option autoImplicit false
namespace RitzPk.PhysicalFrameGeometry
open RitzMain.Analysis.Sobolev Set Filter
variable {d : ℕ} (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)

/-- Compete against the entire matched space, with any additive root constant. -/
theorem ordinary_minimum_v09 (hd : 2 ≤ d) (n : ℕ) (x : G.Trace g k)
    (p : meshMatchedPk (G.finiteCore n).val k) (a : ℝ)
    (ha : ∀ y, G.coreRawTrace (G.finiteCore n) k p y = x.val y + a) :
    ((G.meshResponseFrame g k hk).responseIter (G.ordinaryCapResponse g k hk hconn)
      (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) n).val x x ≤
        meshFieldEnergy (G.finiteCore n).val k p p := by
  have he : G.coreReadRoot g k hk n p = x := by
    apply Subtype.ext
    funext y
    rw [G.coreReadRoot_value, ha, ha, G.trace_anchor_zero]
    ring
  let t := G.finiteCoreFullCapTreeEquiv g k hk n p
  have hh := G.assemblePhysicalCapTree_energy g k hk hd n t.1 t.1 t.2 t.2
  unfold t at hh
  rw [G.assemblePhysicalCapTree_read] at hh
  rw [hh, ← G.ordinaryCapTree_energy]
  exact G.ordinaryCapTree_minimizes g k hk hconn n x t.2.val t.2.property he

theorem lemma_2_1 (hd : 2 ≤ d) (hconv : Convex ℝ (closure (G.outer : Set (E d))))
    (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d)))) :
    let F := G.meshResponseFrame g k hk
    let A := G.ordinaryCapResponse g k hk hconn
    let hp := G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn
    let R := fun n => (F.responseIter A hp n).val
    ∃ (S : F.FixedResponse) (θ c : ℝ), actionPositive S.S ∧ 0 < θ ∧ θ < 1 ∧ 1 ≤ c ∧
      (∀ x, (∑ i, F.weight i * S.S (F.transfer S i x) (F.transfer S i x)) ≤ θ*S.S x x) ∧
      (∀ x, Tendsto (fun n => R n x x) atTop (nhds (S.S x x))) ∧
      ∀ n x,
        let v := G.ordinaryCapCoreField g k hk hconn n x 0
        let u := G.stationaryCoreLinear g k hk hconn S n x
        (∀ y, G.coreRawTrace (G.finiteCore n) k v y = x.val y ∧
          G.coreRawTrace (G.finiteCore n) k u y = x.val y) ∧
        meshFieldEnergy (G.finiteCore n).val k v v = R n x x ∧
        (∀ p a, (∀ y, G.coreRawTrace (G.finiteCore n) k p y = x.val y + a) →
          R n x x ≤ meshFieldEnergy (G.finiteCore n).val k p p) ∧
        R n x x ≤ c*S.S x x ∧
        ‖H01_gradient G.outer (G.stationaryH01Linear g k hk hconn S hconv hactual n x -
          G.ordinaryH01Linear g k hk hconn hconv hactual n x)‖^2 ≤ c*θ^n*S.S x x := by
  intro F A hp R
  let S := F.stationaryResponse
  have hs : actionSymmetric A :=
    G.capResponse_symm g k hk G.capCells_compact G.capCells_interior_nonempty hconn
  obtain ⟨θ,c,hθ,h1,hc,hfloor,hdom,herr⟩ :=
    G.physical_stationary_comparison_constants g k hk hconn S hconv hactual hd
  refine ⟨S,θ,c,F.fixed_positive S,hθ,h1,hc,F.fixed_child_contraction S θ hfloor,
    Completion.Caps.responseIter_tendsto F S A hs hp,?_⟩
  intro n x v u
  refine ⟨fun y => ⟨?_,G.stationaryCoreLinear_root g k hk hconn S n x y⟩,
    G.ordinaryCapCoreField_energy g k hk hconn hd n x 0,
    G.ordinary_minimum_v09 g k hk hconn hd n x,?_,herr n x⟩
  · unfold v
    rw [G.ordinaryCapCoreField_root,add_zero]
  · apply (F.responseIter_bracket S θ c hθ.le h1.le hc hfloor A hp hs hdom n x).2.trans
    apply mul_le_mul_of_nonneg_right _ (S.psd x)
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le h1.le : θ^n ≤ 1) (sub_nonneg.mpr hc)]

end RitzPk.PhysicalFrameGeometry
