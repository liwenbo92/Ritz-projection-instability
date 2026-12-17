import RitzPk.HarmonicV9Value
import RitzPk.Completion.Inputs.ContinuousRates
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace RitzPk.AffineInterior.Harmonic
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation Completion.Inputs Balls
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {r ell : ℝ}

namespace Pack
variable (F : Pack Ω) (a : ℕ → ℝ)
def familySmoothSum (n : ℕ) : TestFunction Ω ℝ ⊤ :=
  ∑ j ∈ Finset.range n, a j • F.source j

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

theorem continuous (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (ht : Tendsto a atTop (𝓝 0)) :
    Continuous (F.value a) := by
  have h : TendstoUniformly (fun n x => familySmoothSum F a n x) (F.value a) atTop := by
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

  exact h.continuous (Eventually.of_forall (f := atTop) fun n => (familySmoothSum F a n).continuous).frequently
end Pack

theorem even {g c : ℝ} (hg : 1 < g) (hc : 0 < c) {y : ℕ → ℝ}
    (h : ∀ j : ℕ, c*g^j / (j+1 : ℝ) ≤ y j) :
    ∃ b : ℝ, 0 < b ∧ ∀ j : ℕ, 1 ≤ j → b*g^j ≤ y (2*j) := by
  have hg0 := zero_lt_one.trans hg
  refine ⟨c*(g-1)/3,by have := sub_pos.mpr hg; positivity,?_⟩
  intro j hj
  apply le_trans _ (h (2*j))
  rw [pow_mul,Nat.cast_mul,Nat.cast_ofNat]
  have hx := power_div_linear_lower (a := g^2) hg0 (by nlinarith) j hj
  rw [pow_two,mul_div_cancel_right₀ _ hg0.ne'] at hx
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj0 := zero_lt_one.trans_le hj'
  have hn := (le_div_iff₀ hj0).mp hx
  rw [le_div_iff₀ (by positivity)]
  have hp := mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hg.le)) (pow_nonneg hg0.le j)
  rw [pow_two]
  linarith only [mul_le_mul_of_nonneg_left hn hc.le,mul_le_mul_of_nonneg_left hj' hp]
end RitzPk.AffineInterior.Harmonic
end
