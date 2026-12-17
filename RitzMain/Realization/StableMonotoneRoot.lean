import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! A quantitative implicit scalar root for continuous monotone fibres.
The graph's Lipschitz constant is the parameter error divided by the lower
fibre slope. -/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped NNReal

namespace RitzMain.Geometry

variable {X : Type*} [PseudoMetricSpace X]

theorem exists_lipschitzOnWith_monotone_roots
    {S : Set X} (f : X → ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    {μ K : ℝ≥0} (hμ : 0 < μ)
    (hCont : ∀ x ∈ S, ContinuousOn (f x) (Icc (-a) a))
    (hLeft : ∀ x ∈ S, f x (-a) ≤ 0) (hRight : ∀ x ∈ S, 0 ≤ f x a)
    (hSlope : ∀ x ∈ S, ∀ s ∈ Icc (-a) a, ∀ t ∈ Icc (-a) a, s ≤ t →
      (μ : ℝ) * (t - s) ≤ f x t - f x s)
    (hParam : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (-a) a,
      |f x t - f y t| ≤ (K : ℝ) * dist x y) :
    ∃ r : X → ℝ, LipschitzOnWith (K / μ) r S ∧
      ∀ x ∈ S, r x ∈ Icc (-a) a ∧ f x (r x) = 0 := by
  classical
  have hex (x : X) (hx : x ∈ S) :
      ∃ t ∈ Icc (-a) a, f x t = 0 :=
    intermediate_value_Icc (by linarith) (hCont x hx) ⟨hLeft x hx, hRight x hx⟩
  let r (x : X) : ℝ := if hx : x ∈ S then Classical.choose (hex x hx) else 0
  have hR (x : X) (hx : x ∈ S) : r x ∈ Icc (-a) a ∧ f x (r x) = 0 := by
    rw [show r x = Classical.choose (hex x hx) by simp [r, hx]]
    exact Classical.choose_spec (hex x hx)
  refine ⟨r, ?_, hR⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hμ' : (0 : ℝ) < (μ : ℝ) := hμ
  have hD : (μ : ℝ) * |r x - r y| ≤ (K : ℝ) * dist x y := by
    rcases le_total (r x) (r y) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      calc
        _ ≤ f x (r y) - f x (r x) := hSlope x hx _ (hR x hx).1 _ (hR y hy).1 h
        _ = f x (r y) - f y (r y) := by rw [(hR x hx).2, (hR y hy).2]
        _ ≤ _ := (le_abs_self _).trans (hParam x hx y hy _ (hR y hy).1)
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      calc
        _ ≤ f y (r x) - f y (r y) := hSlope y hy _ (hR y hy).1 _ (hR x hx).1 h
        _ = f y (r x) - f x (r x) := by rw [(hR y hy).2, (hR x hx).2]
        _ ≤ _ := by
          rw [dist_comm x y]
          exact (le_abs_self _).trans (hParam y hy x hx _ (hR x hx).1)
  rw [Real.dist_eq, NNReal.coe_div, div_mul_eq_mul_div]
  exact (le_div_iff₀ hμ').mpr (by simpa only [mul_comm] using hD)

theorem root_negative_of_pos_at_zero {f : ℝ → ℝ} {a r μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ)
    (hr : r ∈ Icc (-a) a) (hz : f r = 0) (h0 : 0 < f 0)
    (hSlope : ∀ s ∈ Icc (-a) a, ∀ t ∈ Icc (-a) a, s ≤ t →
      μ * (t - s) ≤ f t - f s) : r < 0 := by
  by_contra! hn
  have hs := hSlope 0 ⟨by linarith, ha⟩ r hr hn
  rw [hz, sub_zero] at hs
  linarith [mul_nonneg hμ hn]

end RitzMain.Geometry
