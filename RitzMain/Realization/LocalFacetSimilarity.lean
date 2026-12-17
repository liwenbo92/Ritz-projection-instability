import RitzMain.Interface.Facet.FacetSimilarity

/-! Positive similarity change of variables for a compact measurable patch. -/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open Set MeasureTheory Module

variable {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
variable [InnerProductSpace ℝ A] [InnerProductSpace ℝ B]
variable [FiniteDimensional ℝ A] [FiniteDimensional ℝ B]
variable [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]

theorem facetSimilarity_injective (e : A ≃ₗᵢ[ℝ] B) (c : B) {H : ℝ} (hH : H ≠ 0) :
    Function.Injective (fun p : A => c + e (H • p)) := by
  intro p q hpq
  have h : H • p = H • q := e.injective (add_left_cancel hpq)
  simpa only [smul_smul, inv_mul_cancel₀ hH, one_smul] using congrArg (fun x : A => H⁻¹ • x) h

theorem integral_facetSimilarity_on (e : A ≃ₗᵢ[ℝ] B) (c : B) {H : ℝ} (hH : 0 < H)
    {S : Set A} (hS : IsCompact S) (g : B → ℝ) :
    (∫ p in S, g (c + e (H • p))) =
      (H ^ finrank ℝ A)⁻¹ * ∫ q in (fun p : A => c + e (H • p)) '' S, g q := by
  let T : A → B := fun p => c + e (H • p)
  have hT : Continuous T := continuous_const.add (e.continuous.comp (continuous_id.const_smul H))
  have hI : Function.Injective T := facetSimilarity_injective e c hH.ne'
  have hcomp : (fun p => (T '' S).indicator g (T p)) =
      S.indicator (fun p => g (T p)) := by
    funext p
    by_cases hp : p ∈ S
    · simp [Set.indicator_of_mem hp, Set.indicator_of_mem (Set.mem_image_of_mem T hp)]
    · have h : T p ∉ T '' S := by
        rintro ⟨q, hq, heq⟩
        exact hp (hI heq ▸ hq)
      simp [Set.indicator_of_notMem hp, Set.indicator_of_notMem h]
  change (∫ p in S, g (T p)) = (H ^ finrank ℝ A)⁻¹ * ∫ q in T '' S, g q
  rw [← integral_indicator hS.measurableSet,
    ← integral_indicator (hS.image hT).measurableSet, ← hcomp]
  exact integral_facetSimilarity e c hH.le ((T '' S).indicator g)

end RitzMain.Analysis.Sobolev
