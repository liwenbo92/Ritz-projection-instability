import V09Audit.BandPerturb

noncomputable section
set_option autoImplicit false
namespace RitzPk.BandPerturb

variable {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (d : ι → ℝ) (B C : ι → RealAction Z)

/-- Sum of the rational cell corrections after dividing the energy by the width. -/
def cells (t : ℝ) : RealAction Z := ∑ i, (t / (1+t*d i)) • (B i + t • C i)

theorem cells_zero : cells d B C 0 = 0 := by simp [cells]

theorem cells_symm (hB : ∀ i, actionSymmetric (B i)) (hC : ∀ i, actionSymmetric (C i))
    (t : ℝ) : actionSymmetric (cells d B C t) := by
  intro z w
  simp only [cells,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [hB i z w,hC i z w]

variable [FiniteDimensional ℝ Z]

private theorem finite_bound (A : ι → RealAction Z) :
    ∃ M : ℝ, 0 < M ∧ ∀ i z, |A i z z| ≤ M*‖z‖^2 := by
  have aux (z w : Z) : ∃ M : ℝ, ∀ i ∈ Set.univ, |A i z w| ≤ M := by
    refine ⟨∑ j, |A j z w|, fun i _ => ?_⟩
    exact Finset.single_le_sum (f := fun j => |A j z w|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  obtain ⟨M,hM,h⟩ := bounded_form Set.univ A aux
  refine ⟨M,hM,fun i z => ?_⟩
  rw [sq,← mul_assoc]
  exact h i (Set.mem_univ _) z z

theorem cells_bound : ∃ r M : ℝ, 0 < r ∧ 0 < M ∧ ∀ t ∈ Set.Icc 0 r,
    (∀ i, 0 < 1+t*d i) ∧ ∀ z, |cells d B C t z z| ≤ M*t*‖z‖^2 := by
  let D := 1 + ∑ i, |d i|
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨b,hb,hB⟩ := finite_bound B
  obtain ⟨c,hc,hC⟩ := finite_bound C
  refine ⟨min 1 (1/(2*D)),1 + (Fintype.card ι:ℝ)*(2*(b+c)),by positivity,by positivity,?_⟩
  intro t ht
  have ht0 := ht.1
  have ht1 := ht.2.trans (min_le_left _ _)
  have hs := (le_div_iff₀ (by positivity : 0 < 2*D)).mp (ht.2.trans (min_le_right _ _))
  have den (i : ι) : 1/2 ≤ 1+t*d i := by
    have hdi : |d i| ≤ D := by
      unfold D
      exact (Finset.single_le_sum (f := fun j => |d j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
    have hi := mul_le_mul_of_nonneg_left ((neg_le_abs (d i)).trans hdi) ht0
    linarith only [hi,hs]
  have hden (i : ι) : 0 < 1+t*d i := lt_of_lt_of_le (by norm_num) (den i)
  refine ⟨hden,fun z => ?_⟩
  simp only [cells,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : ι, 2*(b+c)*t*‖z‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (div_nonneg ht0 (hden i).le)]
      have ht2 : t / (1+t*d i) ≤ 2*t := by
        apply (div_le_iff₀ (hden i)).mpr
        linarith only [mul_le_mul_of_nonneg_left (den i) ht0]
      have he : |B i z z+t*C i z z| ≤ (b+c)*‖z‖^2 := by
        apply (abs_add_le _ _).trans
        rw [abs_mul,abs_of_nonneg ht0,add_mul]
        exact add_le_add (hB i z)
          ((mul_le_of_le_one_left (abs_nonneg _) ht1).trans (hC i z))
      exact (mul_le_mul ht2 he (abs_nonneg _) (by positivity)).trans_eq (by ring)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      linarith only [mul_nonneg ht0 (sq_nonneg ‖z‖)]

end RitzPk.BandPerturb
