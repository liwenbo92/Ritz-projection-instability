import RitzPk.Completion.Geometry.CutGraphLimits
import RitzMain.Realization.H01SmoothScalarComposition
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Value truncation in the actual H01 graph

The positive part of a compact Lipschitz function agrees locally with
the active branch at positive values. At every other point it has a
local minimum. This proves the required gradient bound even on the
threshold level. Arbitrary graph elements follow by strong recovery.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Cut
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Distributions Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

def rise (a t : ℝ) := max (t-a) 0

theorem rise_lip (a : ℝ) : LipschitzWith 1 (rise a) := by
  have h : LipschitzWith 1 (fun t : ℝ => t-a) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [Real.dist_eq,sub_sub_sub_cancel_right]
  exact h.max_const 0

theorem rise_zero {a : ℝ} (ha : 0 ≤ a) : rise a 0 = 0 := by
  unfold rise
  exact max_eq_right (by linarith)

theorem rise_norm {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : ‖rise a x‖ ≤ ‖x‖ := by
  simpa only [rise_zero ha,dist_zero_right,NNReal.coe_one,one_mul] using
    (rise_lip a).dist_le_mul x 0

theorem rise_sub (a x y : ℝ) : ‖rise a x - rise a y‖ ≤ ‖x-y‖ := by
  simpa only [dist_eq_norm,NNReal.coe_one,one_mul] using (rise_lip a).dist_le_mul x y

theorem rise_grad (a : ℝ) {f : E d → ℝ} (hf : Continuous f) (x : E d) :
    ‖gradient (rise a ∘ f) x‖ ≤ ‖gradient f x‖ := by
  by_cases hx : a < f x
  · have he : (rise a ∘ f) =ᶠ[𝓝 x] (fun y => f y - a) := by
      filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      exact max_eq_left (sub_nonneg.mpr (le_of_lt hy))
    unfold gradient
    simp only [he.fderiv_eq,fderiv_sub_const,le_refl]
  · have hm : IsLocalMin (rise a ∘ f) x := by
      change ∀ᶠ y in 𝓝 x, rise a (f x) ≤ rise a (f y)
      apply Eventually.of_forall
      intro y
      unfold rise
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hx))]
      exact le_max_right _ _
    unfold gradient
    rw [hm.fderiv_eq_zero,map_zero,norm_zero]
    exact norm_nonneg _

theorem norm_graph (u : H01 D) :
    ‖u‖ = max ‖H01_value D u‖ ‖H01_gradient D u‖ := by
  exact Prod.norm_def (u : GraphL2 d)

theorem value_le (u : H01 D) : ‖H01_value D u‖ ≤ ‖u‖ := by
  rw [norm_graph]
  exact le_max_left _ _

theorem grad_le (u : H01 D) : ‖H01_gradient D u‖ ≤ ‖u‖ := by
  rw [norm_graph]
  exact le_max_right _ _

/-- A uniform gradient bound and arbitrarily small ambient value error
recover a graph pair in the specified domain. -/
theorem recover (D : TopologicalSpace.Opens (E d)) (f : FunctionL2 d) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ δ : ℝ, 0 < δ → ∃ u : H01 D,
      ‖H01_value D u - f‖ ≤ δ ∧ ‖H01_gradient D u‖ ≤ B) :
    ∃ u : H01 D, H01_value D u = f ∧ ‖H01_gradient D u‖ ≤ B := by
  obtain ⟨g,hg,hgB,_⟩ := cut_graph_recovery (D := D) (fun _ => True)
    (fun _ _ _ _ => trivial) f hB (by
      intro δ hδ
      obtain ⟨u,hv,hu⟩ := h δ hδ
      exact ⟨u,trivial,hv,hu⟩)
  exact ⟨⟨(f,g),hg⟩,rfl,hgB⟩

/-- The graph norm on the product is the maximum. -/
theorem test_close (u : H01 D) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : TestFunction D ℝ ⊤, ‖H01_test D φ - u‖ < δ := by
  have hu : (u : GraphL2 d) ∈ closure (Set.range (testPairLinear D)) := u.property
  obtain ⟨q,⟨φ,rfl⟩,hq⟩ := Metric.mem_closure_iff.mp hu δ hδ
  rw [dist_comm,dist_eq_norm] at hq
  exact ⟨φ,hq⟩

/-- Truncation of a compact Lipschitz representative. -/
theorem compact_rise (u : H01 D) {f : E d → ℝ} {L : ℝ≥0}
    (hl : LipschitzWith L f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (D : Set (E d))) (hv : H01_value D u =ᵐ[volume] f)
    {a : ℝ} (ha : 0 ≤ a) :
    ∃ w : H01 D, H01_value D w =ᵐ[volume] (rise a ∘ f) ∧
      ‖H01_gradient D w‖ ≤ ‖H01_gradient D u‖ := by
  obtain ⟨v,hv',hg'⟩ := exists_H01_of_compactLipschitz hl hc D hs
  have he : v = u := H01_value_injective D (Lp.ext (hv'.trans hv.symm))
  subst v
  obtain ⟨w,hw,hwg⟩ := exists_H01_of_compactLipschitz ((rise_lip a).comp hl)
    (hc.comp_left (rise_zero ha)) D ((tsupport_comp_subset (rise_zero ha) f).trans hs)
  refine ⟨w,hw,?_⟩
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hwg,hg'] with x hx hy
  rw [hx,hy]
  exact rise_grad a hl.continuous x

/-- Every level a ≥ 0 works for the genuine test closure, with exact
contraction in both L² coordinates. -/
theorem positive (u : H01 D) {a : ℝ} (ha : 0 ≤ a) :
    ∃ w : H01 D, H01_value D w =ᵐ[volume] (rise a ∘ H01_value D u) ∧
      ‖w‖ ≤ ‖u‖ ∧ ‖H01_gradient D w‖ ≤ ‖H01_gradient D u‖ := by
  let f := rise a ∘ (H01_value D u : E d → ℝ)
  have hm : MemLp f 2 volume :=
    (Lp.memLp (H01_value D u)).of_le
      ((rise_lip a).continuous.comp_aestronglyMeasurable (Lp.memLp (H01_value D u)).1)
      (Eventually.of_forall (fun x => rise_norm ha _))
  let F := hm.toLp f
  have he : ∀ ε : ℝ, 0 < ε → ∃ w : H01 D, H01_value D w = F ∧
      ‖H01_gradient D w‖ ≤ ‖H01_gradient D u‖ + ε := by
    intro ε hε
    apply recover D F (add_nonneg (norm_nonneg _) hε.le)
    intro δ hδ
    obtain ⟨φ,hφ⟩ := test_close u (lt_min hδ hε)
    obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      φ.hasCompactSupport φ.contDiff (by simp)
    obtain ⟨w,hw,hg⟩ := compact_rise (H01_test D φ) hL φ.hasCompactSupport
      φ.tsupport_subset (testPairLinear_value_ae D φ) ha
    refine ⟨w,?_,hg.trans ?_⟩
    · have hdiff := (value_le (H01_test D φ - u)).trans (lt_min_iff.mp hφ).1.le
      rw [map_sub] at hdiff
      apply le_trans _ hdiff
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [Lp.coeFn_sub (H01_value D w) F,
        Lp.coeFn_sub (H01_value D (H01_test D φ)) (H01_value D u),
        hw,hm.coeFn_toLp,testPairLinear_value_ae D φ] with x h1 h2 h3 h4 h5
      change H01_value D (H01_test D φ) x = φ x at h5
      rw [h1,h2,Pi.sub_apply,Pi.sub_apply,h3,show F x = f x from h4,h5]
      exact rise_sub a _ _
    · have hdiff := (grad_le (H01_test D φ - u)).trans (lt_min_iff.mp hφ).2.le
      rw [map_sub] at hdiff
      have hh := norm_sub_norm_le (H01_gradient D (H01_test D φ)) (H01_gradient D u)
      linarith
  obtain ⟨w,hw,_⟩ := he 1 one_pos
  have hwv : H01_value D w =ᵐ[volume] f := by
    rw [hw]
    exact hm.coeFn_toLp
  have hg : ‖H01_gradient D w‖ ≤ ‖H01_gradient D u‖ := by
    by_contra! hbad
    obtain ⟨v,hv,hg⟩ := he _ (half_pos (sub_pos.mpr hbad))
    have hvw := H01_value_injective D (hv.trans hw.symm)
    rw [hvw] at hg
    linarith
  refine ⟨w,hwv,?_,hg⟩
  rw [norm_graph w,norm_graph u]
  refine max_le_max ?_ hg
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hwv] with x hx
  rw [hx]
  exact rise_norm ha _

end RitzPk.Completion.Geometry.Cut
