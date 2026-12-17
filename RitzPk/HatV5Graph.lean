import RitzPk.Completion.Geometry.CutPositivePart
import RitzMain.Realization.PhysicalNodalGluing
import RitzPk.CornerV5Ritz
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Completion.Geometry.Cut
open scoped Classical NNReal ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem graph_positive (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hz : ∀ x ∉ Ω, f x = 0) (hn : ∀ x, 0 ≤ f x) :
    ∃ u : H01 Ω, H01_value Ω u =ᵐ[volume] f := by
  have hc : HasCompactSupport f := hΩ.isCompact_closure.of_isClosed_subset
    isClosed_closure (closure_mono (fun x hx => by by_contra h; exact hx (hz x h)))
  obtain ⟨v,hv,hg⟩ := exists_H01_of_compactLipschitz hf hc ⊤ (subset_univ _)
  let g := H01_value ⊤ v
  have h (δ : ℝ) (hδ : 0 < δ) : ∃ u : H01 Ω,
      ‖H01_value Ω u - g‖ ≤ δ ∧ ‖H01_gradient Ω u‖ ≤ ‖H01_gradient ⊤ v‖ := by
    let w : FunctionL2 d := indicatorConstLp 2 Ω.isOpen.measurableSet
      hΩ.measure_lt_top.ne (1:ℝ)
    let a := δ / (1+‖w‖)
    have ha : 0 < a := by unfold a; positivity
    have hs : tsupport (rise a ∘ f) ⊆ (Ω : Set (E d)) := by
      refine (closure_minimal (t := {x | a ≤ f x}) ?_
        (isClosed_le continuous_const hf.continuous)).trans ?_
      · intro x hx
        by_contra! he
        apply hx
        exact max_eq_right (sub_nonpos.mpr (le_of_not_ge (show ¬ a ≤ f x from he)))
      · intro x hx
        by_contra hh
        exact ha.not_ge ((show a ≤ f x from hx).trans_eq (hz x hh))
    obtain ⟨u,hu,hu'⟩ := exists_H01_of_compactLipschitz ((rise_lip a).comp hf)
      (hc.comp_left (rise_zero ha.le)) Ω hs
    refine ⟨u,le_trans (b := ‖a • w‖) ?_ ?_,?_⟩
    · apply Lp.norm_le_norm_of_ae_le
      have hw : ⇑w =ᵐ[volume] (Ω : Set (E d)).indicator (fun _ => (1:ℝ)) :=
        indicatorConstLp_coeFn
      filter_upwards [hu,hv,hw,Lp.coeFn_sub (H01_value Ω u) g,Lp.coeFn_smul a w]
        with x hx hy hw' h1 h2
      change g x = f x at hy
      rw [h1,h2,Pi.sub_apply,Pi.smul_apply,hx,hy,hw',Function.comp_apply,smul_eq_mul]
      by_cases hm : x ∈ Ω
      · rw [indicator_of_mem hm,mul_one,Real.norm_of_nonneg ha.le,Real.norm_eq_abs]
        have := hn x
        unfold rise
        rw [abs_le]
        rcases le_total (f x - a) 0 with h|h
        · rw [max_eq_right h]; constructor <;> linarith
        · rw [max_eq_left h]; constructor <;> linarith
      · simp [hz x hm,rise_zero ha.le,indicator_of_notMem hm]
    · rw [norm_smul,Real.norm_of_nonneg ha.le]
      exact (mul_le_mul_of_nonneg_left (show ‖w‖ ≤ 1+‖w‖ by linarith) ha.le).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    · apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hu',hg] with x hx hy
      rw [hx,hy]
      exact rise_grad _ hf.continuous _
  obtain ⟨u,hu,_⟩ := recover Ω g (norm_nonneg _) h
  exact ⟨u,by rw [hu]; exact hv⟩

theorem graph_zero (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hz : ∀ x ∉ Ω, f x = 0) : ∃ u : H01 Ω, H01_value Ω u =ᵐ[volume] f := by
  obtain ⟨u,hu⟩ := graph_positive hΩ (hf.max_const 0)
    (fun x hx => by simp [hz x hx]) (fun _ => le_max_right _ _)
  obtain ⟨v,hv⟩ := graph_positive hΩ (hf.neg.max_const 0)
    (fun x hx => by simp [hz x hx]) (fun _ => le_max_right _ _)
  refine ⟨u-v,?_⟩
  rw [map_sub]
  filter_upwards [hu,hv,Lp.coeFn_sub (H01_value Ω u) (H01_value Ω v)] with x hx hy he
  rw [he,Pi.sub_apply,hx,hy]
  change max (f x) 0 - max (-f x) 0 = f x
  rcases le_total (f x) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring

end RitzPk.CornerV5
