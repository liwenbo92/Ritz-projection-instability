import RitzPk.Analysis.AmbientPkRitz
noncomputable section
set_option autoImplicit false
namespace RitzPk.V09Audit
open RitzMain.Analysis.Sobolev Set
variable {d : ℕ} {D B : TopologicalSpace.Opens (E d)}
    (V : Submodule ℝ (H01 D)) [FiniteDimensional ℝ V]
    (hd : 2 ≤ d) (hD : Bornology.IsBounded (D : Set (E d)))

theorem energy_best (w : H01 D) :
    ‖H01_gradient D (w-finiteTrialRitz D V hd hD w)‖ =
      ⨅ v : V, ‖H01_gradient D (w-v.val)‖ := by
  apply le_antisymm
  · exact le_ciInf fun v => finiteTrialRitz_best_approximation D V hd hD w v
  exact ciInf_le (f := fun v : V => ‖H01_gradient D (w-v.val)‖)
    ⟨0,by rintro _ ⟨v,rfl⟩; exact norm_nonneg _⟩
    ⟨_,finiteTrialRitz_mem D V hd hD w⟩

theorem one_projection (h : D ≤ B) (f fJ : H01 B) :
    let P := innerFiniteTrialRitz D B h V hd hD
    let e := ⨅ v : extendedTrial D B h V, ‖H01_gradient B (f-v.val)‖
    ‖H01_gradient B (P fJ-f)‖ ≤ ‖H01_gradient B (fJ-f)‖ + e ∧
      e = ‖H01_gradient B (P f-f)‖ := by
  intro P e
  let p : extendedTrial D B h V := ⟨P f,innerFiniteTrialRitz_mem D B h V hd hD f⟩
  have he : e = ‖H01_gradient B (f-p.val)‖ := by
    apply le_antisymm
    · exact ciInf_le (f := fun v : extendedTrial D B h V => ‖H01_gradient B (f-v.val)‖)
        ⟨0,by rintro _ ⟨v,rfl⟩; exact norm_nonneg _⟩ p
    exact le_ciInf fun v => innerFiniteTrialRitz_best_approximation D B h V hd hD f v
  rw [he]
  refine ⟨innerFiniteTrialRitz_comparison D B h V hd hD f fJ p,?_⟩
  rw [map_sub,map_sub,norm_sub_rev]
end RitzPk.V09Audit
end
