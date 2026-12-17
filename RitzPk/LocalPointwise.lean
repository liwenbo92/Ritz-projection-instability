import RitzPk.LocalCoercive

/-!
# The localization estimate before taking closure
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.LocalEnergy
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric InnerProductSpace
open scoped ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Assumptions on the scalar weight. Only its range inside Ω is needed. -/
structure Weight (Ω : TopologicalSpace.Opens (E d)) (a : E d) (R b A : ℝ) : Prop where
  hR : 0 < R
  hA : 1 ≤ A
  hb : A⁻¹ ≤ (d:ℝ)-2+2*b
  range : ∀ x ∈ Ω, numer R b (rho a R x) ∈ Icc 1 2

variable {a : E d} {R b A : ℝ} {S : Set (E d)}

theorem Weight.indicator (hd : 2 ≤ d) (w : Weight Ω a R b A)
    (hS : S ⊆ closedBall a R) (u : TestFunction Ω ℝ ⊤) (x : E d) :
    S.indicator (fun y => (u y)^2) x ≤
      4*R^2*(radial (test u a w.hR b) a x + 8*A*‖gradient u x‖^2) := by
  have ha : 0 < A := lt_of_lt_of_le zero_lt_one w.hA
  by_cases hx : x ∈ Ω
  · obtain ⟨hn, hn'⟩ := w.range x hx
    obtain ⟨he,hi⟩ := divergence_bounds (r := ‖x-a‖) hd w.hR w.hA w.hb hn
    have hc := cross_bound (u := u x) ha (rho_pos a w.hR x) (norm_nonneg (x-a))
      (le_add_of_nonneg_left (sq_nonneg R)) he (norm_nonneg (gradient u x))
      (abs_real_inner_le_norm (gradient u x) (x-a)) hn hn'
    have ho : (u x)^2*divergence d R b ‖x-a‖/2 ≤
        radial (test u a w.hR b) a x + 8*A*‖gradient u x‖^2 := by
      rw [radial_test]
      unfold factor
      linarith only [hc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ho (by positivity : 0 ≤ 4*R^2))
    by_cases h : x ∈ S
    · rw [Set.indicator_of_mem h]
      have hr : ‖x-a‖ ≤ R := by simpa only [mem_closedBall,dist_eq_norm] using hS h
      nlinarith only [mul_le_mul_of_nonneg_left
        (hi (pow_le_pow_left₀ (norm_nonneg _) hr 2)) (sq_nonneg (u x))]
    · rw [Set.indicator_of_notMem h]
      have hdv : 0 ≤ divergence d R b ‖x-a‖ :=
        nonneg_of_mul_nonneg_left
          (nonneg_of_mul_nonneg_left (zero_le_one.trans he) (rho_pos a w.hR x)) ha
      positivity
  · have hu : u x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (u.tsupport_subset h))
    rw [radial_test]
    simp only [hu,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,mul_zero,zero_add]
    rw [show S.indicator (fun y => (u y)^2) x = 0 by by_cases h : x ∈ S <;> simp [h,hu]]
    positivity

theorem Weight.integral (hd : 2 ≤ d) (w : Weight Ω a R b A)
    (hS : S ⊆ closedBall a R) (hs : MeasurableSet S) (u : TestFunction Ω ℝ ⊤) :
    (∫ x in S, (u x)^2) ≤ 32*A*R^2*(∫ x, ‖gradient u x‖^2) := by
  have hgi := test_memLp_gradient Ω u
  have hI := (memLp_two_iff_integrable_sq_norm hgi.1).mp hgi
  have hfi := test_memLp_value Ω u
  have hJ : Integrable (fun x => (u x)^2) volume := by
    simpa only [Real.norm_eq_abs,sq_abs] using
      (memLp_two_iff_integrable_sq_norm hfi.1).mp hfi
  have hr := radial_integrable (test u a w.hR b) a
  have hm := integral_mono (hJ.indicator hs)
    ((hr.add (hI.const_mul (8*A))).const_mul (4*R^2)) (w.indicator hd hS u)
  rw [integral_indicator hs, integral_const_mul] at hm
  simp only [Pi.add_apply] at hm
  rw [integral_add hr (hI.const_mul (8*A)),
    radial_zero,integral_const_mul] at hm
  convert! hm using 1
  ring

end RitzPk.LocalEnergy
