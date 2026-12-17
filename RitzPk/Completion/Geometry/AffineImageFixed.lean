import RitzPk.Completion.Geometry.CellwiseLift

/-!
# A fixed realization from a single affine image mesh

The ambient map sends the original domain onto the affine one. Use its
inverse as the exact forward chart on every reference simplex. This
step has no smoothness or regular-openness premise.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set
open scoped NNReal

theorem fixed_realization_of_affine_image {d : ℕ} {Ω D : TopologicalSpace.Opens (E d)}
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (M : BoundaryFittedMesh D) (e : E d ≃ₜ E d) (L : ℝ) (hL : 0 < L)
    (he : e '' (Ω : Set (E d)) = (D : Set (E d)))
    (hk : ∀ x y, dist (e x) (e y) ≤ L * dist x y)
    (hj : ∀ x y, dist (e.symm x) (e.symm y) ≤ L * dist x y) :
    Nonempty (FixedRealization Ω) := by
  have hD : (D : Set (E d)).Nonempty := by
    rw [← he]
    exact hne.image e
  let q := (CellwiseLift.enumeration M).2
  have hn := CellwiseLift.count_pos M hD
  have hlip : LipschitzWith (⟨L,hL.le⟩ : ℝ≥0) e.symm :=
    LipschitzWith.of_dist_le_mul hj
  refine ⟨{
    mesh := FaithfulLift.mesh M q hn hΩ e he hlip
    faceToFace := FaithfulLift.face_to_face M q hn hΩ e he hlip
    compatible := FaithfulLift.compatible M q hn hΩ e he hlip
    boundaryFitted := FaithfulLift.boundary_fitted M q hn hΩ e he hlip
    chartBound := fun _ => L
    chartBiLipschitz := ?_ }⟩
  intro i
  refine ⟨hL,?_⟩
  intro x _ y _
  refine ⟨?_,hj x y⟩
  have h := hk (e.symm x) (e.symm y)
  rw [e.apply_symm_apply,e.apply_symm_apply] at h
  exact (div_le_iff₀ hL).mpr (h.trans_eq (mul_comm _ _))

end RitzPk.Completion.Geometry
