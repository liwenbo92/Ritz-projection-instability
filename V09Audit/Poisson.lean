import RitzPk.Completion.Public.ExactAffineExplicit
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
set_option autoImplicit false
namespace RitzPk.V09Audit
open RitzMain.Analysis.Sobolev InnerProductSpace Set
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- A continuous load on the graph-norm space gives a unique energy solution,
even on an irregular bounded open set. -/
theorem poisson_solution (hd : 2 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (F : H01 Ω →L[ℝ] ℝ) :
    ∃! u : H01 Ω, ∀ v : H01 Ω, H01_dirichlet Ω u v = F v := by
  letI := H01Energy_completeSpace hd Ω hΩ
  let A := H01Energy_equiv hd Ω hΩ
  let w := (toDual ℝ (H01Energy Ω)).symm (F.comp (A.symm : H01Energy Ω →L[ℝ] H01 Ω))
  have he (v : H01 Ω) : H01_dirichlet Ω (A.symm w) v = F v := by
    change inner ℝ (A (A.symm w)) (A v) = F v
    rw [A.apply_symm_apply]
    unfold w
    rw [toDual_symm_apply,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,A.symm_apply_apply]
  refine ⟨A.symm w,he,fun u hu => ?_⟩
  apply sub_eq_zero.mp
  apply (H01_dirichlet_self_eq_zero_iff hd Ω hΩ _).mp
  let v := u - A.symm w
  have h := (hu v).trans (he v).symm
  change H01_dirichlet Ω (u-A.symm w) v = 0
  unfold H01_dirichlet at *
  rw [map_sub,inner_sub_left]
  exact sub_eq_zero.mpr h
/-- The same weak solution works for every fitted mesh and degree. -/
theorem poisson_galerkin (hd : 2 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (F : H01 Ω →L[ℝ] ℝ) :
    ∃ u : H01 Ω, (∀ v : H01 Ω, H01_dirichlet Ω u v = F v) ∧
      ∀ (k : ℕ) (M : BoundaryFittedMesh Ω) (w : H01 Ω),
        (w ∈ simplicialFullPk Ω k M.complex ∧
          ∀ v : simplicialFullPk Ω k M.complex, H01_dirichlet Ω w v.val = F v.val) ↔
        w = meshRitz hd Ω hΩ k M u := by
  obtain ⟨u,hu,_⟩ := poisson_solution hd hΩ F
  refine ⟨u,hu,?_⟩
  intro k M w
  obtain ⟨hm,he⟩ := meshRitz_variational hd Ω hΩ k M u
  constructor
  · rintro ⟨hw,h⟩
    let v : simplicialFullPk Ω k M.complex := ⟨_,Submodule.sub_mem _ hw hm⟩
    have hz := (h v).trans ((he v).trans (hu v.val)).symm
    apply sub_eq_zero.mp
    apply (H01_dirichlet_self_eq_zero_iff hd Ω hΩ _).mp
    change H01_dirichlet Ω (w - meshRitz hd Ω hΩ k M u) v.val = 0
    unfold H01_dirichlet at *
    rw [map_sub,inner_sub_left]
    exact sub_eq_zero.mpr hz
  · rintro rfl
    exact ⟨hm,fun v => (he v).trans (hu v.val)⟩

end RitzPk.V09Audit
end
