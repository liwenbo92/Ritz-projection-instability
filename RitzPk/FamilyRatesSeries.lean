import RitzPk.Completion.Inputs.ContinuousRates
import RitzPk.Completion.Inputs.Catalogue

/-!
# Exact disjoint series estimates on a chosen family

Positive physical generations J correspond to the Lean index j = J-1.
The first n summands therefore contain exactly the generations 1 through
n. Both the graph norm and the pointwise representative are retained.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Completion.Inputs Set Filter
open scoped Topology Distributions BigOperators

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  (F : DisjointPhysicalFamily Ω k) (a : ℕ → ℝ)

/-- The actual finite smooth partial sum. -/
def familySmoothSum (n : ℕ) : TestFunction Ω ℝ ⊤ :=
  ∑ j ∈ Finset.range n, a j • F.source j

/-- Exact energy and pairing identities supplement the existing sharp
upper and lower estimates. The zero limit is required only for the
uniform and continuous conclusions. -/
structure FamilySeries (u : H01 Ω) (v : E d → ℝ) : Prop where
  energy : HasSum (fun j : ℕ => (a j)^2 *
    ‖H01_gradient Ω (H01_test Ω (F.source j))‖^2) (‖H01_gradient Ω u‖^2)
  pairing : ∀ j, H01_dirichlet Ω u (F.dual j) =
    a j * H01_dirichlet Ω (H01_test Ω (F.source j)) (F.dual j)
  peak : ∃ x, v x = 1
  range : ∀ x, 0 ≤ v x ∧ v x ≤ 1
  zero : v F.accumulation = 0
  convergence : Tendsto (fun n => H01_test Ω (familySmoothSum F a n)) atTop (𝓝 u)
  tail : ∀ n x, |v x - familySmoothSum F a n x| ≤ sSup (a '' Ici n)
  uniform : Tendsto a atTop (𝓝 0) →
    TendstoUniformly (fun n x => familySmoothSum F a n x) v atTop
  continuous : Tendsto a atTop (𝓝 0) → Continuous v

private theorem familyTail (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (n : ℕ) (x : E d) :
    |F.value a x - familySmoothSum F a n x| ≤ sSup (a '' Ici n) := by
  have hb : BddAbove (a '' Ici n) := by
    refine ⟨1,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact (ha j).2
  have hh (j : ℕ) (hj : n ≤ j) : a j ≤ sSup (a '' Ici n) :=
    le_csSup hb (mem_image_of_mem _ hj)
  have hp := (ha n).1.trans (hh n le_rfl)
  have he : familySmoothSum F a n x = ∑ j ∈ Finset.range n, a j * F.source j x := by
    simp [familySmoothSum,smul_eq_mul]
  rw [he]
  by_cases hx : ∃ j, F.source j x ≠ 0
  · obtain ⟨j,hj⟩ := hx
    rw [F.value_at_nonzero a x j hj]
    by_cases hjn : j < n
    · rw [Finset.sum_eq_single j,sub_self,abs_zero]
      · exact hp
      · intro i _ hij
        rw [F.source_zero_of_other x j hj i hij,mul_zero]
      · exact fun h => False.elim (h (Finset.mem_range.mpr hjn))
    · have hz : ∑ i ∈ Finset.range n, a i * F.source i x = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hij := (Finset.mem_range.mp hi).trans_le (le_of_not_gt hjn)
        rw [F.source_zero_of_other x j hj i hij.ne,mul_zero]
      rw [hz,sub_zero,abs_of_nonneg (mul_nonneg (ha j).1 (F.sourceRange j x).1)]
      exact (mul_le_of_le_one_right (ha j).1 (F.sourceRange j x).2).trans (hh j (le_of_not_gt hjn))
  · have hx' : ∀ j, F.source j x = 0 := by simpa using hx
    simp only [F.value_at_zero a x hx',hx',mul_zero,Finset.sum_const_zero,sub_zero,abs_zero]
    exact hp

theorem familySeries (hd : 2 ≤ d) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hfirst : a 0 = 1) :
    FamilySeries F a (F.input a) (F.value a) := by
  have hb (j : ℕ) : |a j| ≤ 1 := by rw [abs_of_nonneg (ha j).1]; exact (ha j).2
  refine ⟨F.input_energy_hasSum hd a hb,F.input_pairing hd a hb,F.value_peak a 0 hfirst,
    F.value_range a ha,F.value_at_accumulation a,?_,familyTail F a ha,?_,F.value_continuous a hb⟩
  · have he (n : ℕ) : H01_test Ω (familySmoothSum F a n) =
        ∑ j ∈ Finset.range n, a j • H01_test Ω (F.source j) := by
      change testInH01Linear Ω (∑ j ∈ Finset.range n, a j • F.source j) = _
      simp only [map_sum,map_smul]
      rfl
    simpa only [he,DisjointPhysicalFamily.input,fixedSeries] using
      (F.summable hd a hb).hasSum.tendsto_sum_nat
  · intro ht
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
    filter_upwards [eventually_ge_atTop N] with n hn
    intro x
    rw [Real.dist_eq]
    apply (familyTail F a ha n x).trans_lt
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply csSup_le ⟨a n,mem_image_of_mem _ (le_refl n)⟩
    rintro _ ⟨j,hj,rfl⟩
    exact (hN j (hn.trans hj)).le

/-- Nonnegative disjoint summands preserve the same two-point modulus.
For one direction use the summand active at the first point. Its value
at the second point is bounded above by the entire sum there. -/
theorem familyModulus (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (α C : ℝ) (hC : 0 ≤ C)
    (h : ∀ j x y, |a j * F.source j x - a j * F.source j y| ≤ C * dist x y ^ α) :
    ∀ x y, |F.value a x - F.value a y| ≤ C * dist x y ^ α := by
  have hle (x y : E d) : F.value a x - F.value a y ≤ C * dist x y ^ α := by
    by_cases hx : ∃ j, F.source j x ≠ 0
    · obtain ⟨j,hj⟩ := hx
      have hv : a j * F.source j y ≤ F.value a y := by
        by_cases hy : F.source j y = 0
        · rw [hy,mul_zero]
          exact (F.value_range a ha y).1
        · exact (F.value_at_nonzero a y j hy).symm.le
      rw [F.value_at_nonzero a x j hj]
      exact (sub_le_sub_left hv _).trans ((le_abs_self _).trans (h j x y))
    · have hz : ∀ j, F.source j x = 0 := by simpa using hx
      rw [F.value_at_zero a x hz,zero_sub]
      exact (neg_nonpos.mpr (F.value_range a ha y).1).trans
        (mul_nonneg hC (Real.rpow_nonneg dist_nonneg _))
  intro x y
  refine abs_le.mpr ⟨?_,hle x y⟩
  rw [neg_le,neg_sub,dist_comm]
  exact hle y x

/-- Sharp global Hölder seminorm, using positivity to avoid a factor
of two and the exact profile scale to cancel the coefficient. -/
theorem familyHolder (A α L : ℝ) (hA : 1 < A) (hα : 0 < α) (hα1 : α ≤ 1)
    (hL : 0 < L)
    (hLip : ∀ j x y, |F.source j x - F.source j y| ≤ L * A^(j+1) * dist x y) :
    ∀ x y, |F.value (holderCoefficient A α) x - F.value (holderCoefficient A α) y| ≤
      (L*A)^α * dist x y ^ α := by
  have hA' := zero_lt_one.trans hA
  have hLA := mul_pos hL hA'
  apply familyModulus F _ (holderCoefficient_range A α hA hα) α _
    (Real.rpow_nonneg hLA.le _)
  intro j x y
  have hz := abs_nonneg (F.source j x - F.source j y)
  have hz1 : |F.source j x - F.source j y| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [(F.sourceRange j x).1,(F.sourceRange j x).2,
      (F.sourceRange j y).1,(F.sourceRange j y).2]
  have hr : |F.source j x - F.source j y| ≤ |F.source j x - F.source j y|^α := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hz hz1 hα.le hα1
  have hc : 0 ≤ holderCoefficient A α j := (holderCoefficient_range A α hA hα j).1
  rw [← mul_sub,abs_mul,abs_of_nonneg hc]
  apply (mul_le_mul_of_nonneg_left (hr.trans (Real.rpow_le_rpow hz (hLip j x y) hα.le)) hc).trans
  rw [show L * A^(j+1) = L*A*A^j by rw [pow_succ]; ring,
      Real.mul_rpow (mul_nonneg hLA.le (pow_nonneg hA'.le j)) dist_nonneg,
      Real.mul_rpow hLA.le (pow_nonneg hA'.le j)]
  calc
    _ = (holderCoefficient A α j * (A^j)^α) * (L*A)^α * dist x y ^ α := by ring
    _ ≤ _ := by rw [holderCoefficient_scale_cancel A α hA' j,one_mul]

end RitzPk
