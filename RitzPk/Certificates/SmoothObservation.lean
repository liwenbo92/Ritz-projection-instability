import RitzPk.Analysis.WeakHarmonicPolynomial
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
Actual smooth detector normalization on the requested open support.

Every real compact smooth test is the difference of two nonnegative
compact smooth tests on the SAME open set.  The proof constructs a finite
sum of physical bumps dominating its support.  Consequently a nonzero
real-linear observation (also a complex-valued one) is detected by a
nonnegative test, which is then normalized to have attained maximum one.

The final polynomial corollary derives the initial nonzero observation
from a nonzero actual Laplacian.  These statements do not pretend to prove
the stationary expanding-eigenfield detector: that application still needs
the full-facet harmonic-transmission and parent uniqueness arguments.

Continuation source, not kernel checked in this environment.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set Metric MeasureTheory
open scoped BigOperators Distributions

variable {d k : ℕ}

/-- A finite sum of genuine bumps supported inside U dominates one on
any prescribed compact subset of U.  No containing ball is allowed to
cross a hole or a removed cut in U. -/
theorem exists_nonnegative_test_majorant
    (U : TopologicalSpace.Opens (E d)) {K : Set (E d)}
    (hK : IsCompact K) (hKU : K ⊆ (U : Set (E d))) :
    ∃ χ : TestFunction U ℝ ⊤,
      (∀ x, 0 ≤ χ x) ∧ (∀ x ∈ K, 1 ≤ χ x) := by
  classical
  have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ ball x.val r ⊆ (U : Set (E d)) :=
    fun x => Metric.isOpen_iff.mp U.isOpen x.val (hKU x.property)
  choose r hr hball using hrad
  let b : ∀ x : K, ContDiffBump x.val := fun x =>
    ⟨r x / 3, r x / 2, by linarith [hr x], by linarith [hr x]⟩
  have hbU (x : K) : tsupport (b x : E d → ℝ) ⊆ (U : Set (E d)) := by
    rw [(b x).tsupport_eq]
    intro y hy
    apply hball x
    change dist y x.val < r x
    have hy' : dist y x.val ≤ r x / 2 := hy
    linarith [hr x]
  let β : K → TestFunction U ℝ ⊤ := fun x =>
    ⟨b x, (b x).contDiff, (b x).hasCompactSupport, hbU x⟩
  let V : K → Set (E d) := fun x => ball x.val (r x / 3)
  have hcover : K ⊆ ⋃ x : K, V x := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    exact mem_ball_self (by linarith [hr ⟨x, hx⟩])
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V (fun _ => isOpen_ball) hcover
  let χ : TestFunction U ℝ ⊤ := ∑ x ∈ s, β x
  have hχ (y : E d) : χ y = ∑ x ∈ s, (b x) y := by
    simp [χ, β]
  refine ⟨χ, ?_, ?_⟩
  · intro y
    rw [hχ]
    exact Finset.sum_nonneg (fun x hx => (b x).nonneg)
  · intro y hy
    obtain ⟨x, hxs, hyV⟩ := mem_iUnion₂.mp (hs hy)
    have hone : (b x) y = 1 :=
      (b x).one_of_mem_closedBall (ball_subset_closedBall hyV)
    rw [hχ, ← hone]
    exact Finset.single_le_sum (fun z hz => (b z).nonneg) hxs

/-- Positivity is produced by an explicit supported decomposition.  It
is not an additional hypothesis on the original detector. -/
theorem test_eq_sub_nonnegative
    (U : TopologicalSpace.Opens (E d)) (φ : TestFunction U ℝ ⊤) :
    ∃ φplus φminus : TestFunction U ℝ ⊤,
      (∀ x, 0 ≤ φplus x) ∧ (∀ x, 0 ≤ φminus x) ∧
      φ = φplus - φminus := by
  obtain ⟨χ, hχ, hχone⟩ := exists_nonnegative_test_majorant U
    φ.hasCompactSupport φ.tsupport_subset
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn φ.contDiff.continuous.continuousOn
  let M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hbound (x : E d) : |φ x| ≤ M * χ x := by
    by_cases hx : x ∈ tsupport (φ : E d → ℝ)
    · have hφx : |φ x| ≤ M := by
        have hh := (hC x hx).trans (le_max_left C 0)
        simpa only [Real.norm_eq_abs] using hh
      have hχx := hχone x hx
      exact hφx.trans (by nlinarith)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact mul_nonneg hM (hχ x)
  refine ⟨φ + M • χ, M • χ, ?_, ?_, ?_⟩
  · intro x
    change 0 ≤ φ x + M * χ x
    linarith [neg_abs_le (φ x), hbound x]
  · intro x
    change 0 ≤ M * χ x
    exact mul_nonneg hM (hχ x)
  · abel

/-- A real-linear observation with a nonzero value is detected by a
nonnegative real smooth test.  F may be complex; no real-eigenvalue
assumption is introduced by this positivity conversion. -/
theorem exists_nonnegative_smooth_detector
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (U : TopologicalSpace.Opens (E d))
    (L : TestFunction U ℝ ⊤ →ₗ[ℝ] F)
    (φ : TestFunction U ℝ ⊤) (hφ : L φ ≠ 0) :
    ∃ ψ : TestFunction U ℝ ⊤, (∀ x, 0 ≤ ψ x) ∧ L ψ ≠ 0 := by
  obtain ⟨φplus, φminus, hplus, hminus, heq⟩ := test_eq_sub_nonnegative U φ
  by_cases hp : L φplus = 0
  · refine ⟨φminus, hminus, ?_⟩
    intro hm
    apply hφ
    rw [heq, map_sub, hp, hm, sub_self]
  · exact ⟨φplus, hplus, hp⟩

/-- A nonzero nonnegative test has a strictly positive attained global
maximum.  Compactness is used on its literal topological support. -/
theorem nonnegative_test_attains_positive_maximum
    (U : TopologicalSpace.Opens (E d)) (φ : TestFunction U ℝ ⊤)
    (hφ : ∀ x, 0 ≤ φ x) (hne : φ ≠ 0) :
    ∃ x : E d, 0 < φ x ∧ ∀ y : E d, φ y ≤ φ x := by
  classical
  have hex : ∃ y : E d, φ y ≠ 0 := by
    by_contra hn
    push_neg at hn
    apply hne
    apply TestFunction.ext
    intro y
    exact hn y
  obtain ⟨y, hy⟩ := hex
  have hyK : y ∈ tsupport (φ : E d → ℝ) := subset_closure hy
  obtain ⟨x, hx, hmax⟩ := φ.hasCompactSupport.exists_isMaxOn ⟨y, hyK⟩
    φ.contDiff.continuous.continuousOn
  have hxpos : 0 < φ x :=
    (lt_of_le_of_ne (hφ y) (Ne.symm hy)).trans_le (hmax hyK)
  refine ⟨x, hxpos, ?_⟩
  intro z
  by_cases hz : z ∈ tsupport (φ : E d → ℝ)
  · exact hmax hz
  · rw [image_eq_zero_of_notMem_tsupport hz]
    exact hxpos.le

/-- Fully normalized, nonnegative, real, compact smooth detector, on
the original open support, with an attained value one. -/
theorem exists_unit_nonnegative_smooth_detector
    {F : Type*} [AddCommGroup F] [Module ℝ F]
    (U : TopologicalSpace.Opens (E d))
    (L : TestFunction U ℝ ⊤ →ₗ[ℝ] F)
    (φ : TestFunction U ℝ ⊤) (hφ : L φ ≠ 0) :
    ∃ ψ : TestFunction U ℝ ⊤,
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∃ x, ψ x = 1) ∧ L ψ ≠ 0 := by
  obtain ⟨χ, hχ, hLχ⟩ := exists_nonnegative_smooth_detector U L φ hφ
  have hχne : χ ≠ 0 := by
    intro hz
    apply hLχ
    rw [hz, map_zero]
  obtain ⟨x, hx, hmax⟩ := nonnegative_test_attains_positive_maximum U χ hχ hχne
  let ψ : TestFunction U ℝ ⊤ := (χ x)⁻¹ • χ
  have hψ (y : E d) : ψ y = (χ x)⁻¹ * χ y := rfl
  refine ⟨ψ, ?_, ?_, ?_⟩
  · intro y
    rw [hψ]
    refine ⟨mul_nonneg (inv_nonneg.mpr hx.le) (hχ y), ?_⟩
    calc
      (χ x)⁻¹ * χ y ≤ (χ x)⁻¹ * χ x :=
        mul_le_mul_of_nonneg_left (hmax y) (inv_nonneg.mpr hx.le)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hx)
  · exact ⟨x, (hψ x).trans (inv_mul_cancel₀ (ne_of_gt hx))⟩
  · intro hz
    have hh := congrArg (fun v : F => (χ x) • v) hz
    change (χ x) • L ((χ x)⁻¹ • χ) = (χ x) • (0 : F) at hh
    rw [map_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hx), one_smul, smul_zero] at hh
    exact hLχ hh

/-- The nonnegative unit detector really exists for any polynomial
whose actual Laplacian is nonzero, in every prescribed nonempty open
patch.  No detector or separation record is an input. -/
theorem exists_unit_polynomial_detector
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k)
    (U : TopologicalSpace.Opens (E d)) (hne : (U : Set (E d)).Nonempty)
    (hnot : polynomialLaplacian p ≠ 0) :
    ∃ ψ : TestFunction U ℝ ⊤,
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∃ x, ψ x = 1) ∧
      (∫ x : E d, inner ℝ (gradient p x) (gradient (ψ : E d → ℝ) x)) ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_smooth_polynomial_detector hp U hne hnot
  exact exists_unit_nonnegative_smooth_detector U (polynomialTestEnergyLinear U hp) φ hφ

end RitzPk
