import RitzPk.Polynomial.LineIdentity
import RitzMain.Geometry.FirstOrderRemainder

/-! Degree reduction for actual directional derivatives. Induct on the
number of factors rather than silently using coordinatewise degree. The
zero-degree case is proved separately to handle Nat subtraction. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators
variable {d k : ℕ}

def directional (v : E d) (f : E d → ℝ) : E d → ℝ := fun x => fderiv ℝ f x v

theorem directional_add (v : E d) {f g : E d → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    directional v (f + g) = directional v f + directional v g := by
  funext x
  have h := ((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv
  change fderiv ℝ (f + g) x v = _
  rw [h]
  rfl

theorem directional_smul (v : E d) (r : ℝ) {f : E d → ℝ}
    (hf : Differentiable ℝ f) : directional v (r • f) = r • directional v f := by
  funext x
  change fderiv ℝ (fun y => r * f y) x v = r * fderiv ℝ f x v
  rw [((hf x).hasFDerivAt.const_mul r).fderiv]
  rfl

theorem directional_mul (v : E d) {f g : E d → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    directional v (f * g) = directional v f * g + f * directional v g := by
  funext x
  change fderiv ℝ (f * g) x v = _
  rw [((hf x).hasFDerivAt.mul (hg x).hasFDerivAt).fderiv]
  simp [directional, smul_eq_mul, mul_comm, add_comm]

theorem directional_const (v : E d) (a : ℝ) : directional v (fun _ => a) = 0 := by
  funext x
  simp [directional]

theorem directional_coordinate (v : E d) (i : Fin d) :
    directional v (fun x => x i) = fun _ => v i := by
  funext x
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i
  change fderiv ℝ L x v = v i
  rw [L.hasFDerivAt.fderiv]
  rfl

private theorem directional_sum (v : E d) {ι : Type*} (s : Finset ι)
    (f : ι → E d → ℝ) (hf : ∀ i, Differentiable ℝ (f i)) :
    directional v (∑ i ∈ s, f i) = ∑ i ∈ s, directional v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using! directional_const v 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, directional_add v (hf i) (by
      exact Differentiable.sum fun j hj => hf j), ih]

/-- Degree n+1 coordinate powers have a derivative in degree n. -/
theorem directional_coordinate_pow_mem (v : E d) (i : Fin d) (n : ℕ) :
    directional v ((fun x : E d => x i) ^ (n+1)) ∈ totalDegreeSpace d n := by
  let f : E d → ℝ := fun x => x i
  have hpow (m : ℕ) : f ^ m ∈ totalDegreeSpace d m := by
    simpa only [one_mul] using totalDegree_pow_mem (coordinate_mem d i) m
  induction n with
  | zero =>
    simpa only [Nat.zero_add, pow_one, f, directional_coordinate] using const_mem d 0 (v i)
  | succ n ih =>
    change directional v (f ^ (n+1+1)) ∈ totalDegreeSpace d (n+1)
    rw [pow_succ, directional_mul v
      ((totalDegree_contDiff (hpow (n+1))).differentiable (by simp))
      ((coordinate_contDiff d i).differentiable (by simp)), directional_coordinate]
    apply (totalDegreeSpace d (n+1)).add_mem
    · exact totalDegree_mul_mem ih (coordinate_mem d i)
    · simpa only [Nat.add_zero] using totalDegree_mul_mem (hpow (n+1)) (const_mem d 0 (v i))

/-- A finite product of degree n_i factors with derivatives in degree
n_i-1 has the expected degree drop. Constant factors have zero derivative,
not a fictitious negative-degree space. -/
private theorem directional_prod_degree (v : E d) {ι : Type*} (s : Finset ι)
    (n : ι → ℕ) (f : ι → E d → ℝ)
    (hf : ∀ i, f i ∈ totalDegreeSpace d (n i))
    (hd : ∀ i, directional v (f i) ∈ totalDegreeSpace d (n i - 1))
    (hz : ∀ i, n i = 0 → directional v (f i) = 0) :
    directional v (∏ i ∈ s, f i) ∈ totalDegreeSpace d ((∑ i ∈ s, n i) - 1) ∧
    ((∑ i ∈ s, n i) = 0 → directional v (∏ i ∈ s, f i) = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, Nat.zero_sub]
    rw [show (1 : E d → ℝ) = (fun _ => 1) from rfl, directional_const]
    exact ⟨(totalDegreeSpace d 0).zero_mem, fun _ => rfl⟩
  | @insert i s hi ih =>
    let m := ∑ j ∈ s, n j
    have hp : (∏ j ∈ s, f j) ∈ totalDegreeSpace d m := totalDegree_prod_mem s n f hf
    rw [Finset.prod_insert hi, Finset.sum_insert hi, directional_mul v
      ((totalDegree_contDiff (hf i)).differentiable (by simp))
      ((totalDegree_contDiff hp).differentiable (by simp))]
    change directional v (f i) * (∏ j ∈ s, f j) + f i * directional v (∏ j ∈ s, f j) ∈
      totalDegreeSpace d (n i + m - 1) ∧ _
    constructor
    · apply (totalDegreeSpace d (n i+m-1)).add_mem
      · by_cases h : n i = 0
        · rw [hz i h, zero_mul]; exact (totalDegreeSpace d _).zero_mem
        · exact totalDegreeSpace_mono (show n i - 1 + m ≤ n i+m-1 by omega)
            (totalDegree_mul_mem (hd i) hp)
      · by_cases h : m = 0
        · rw [ih.2 h, mul_zero]; exact (totalDegreeSpace d _).zero_mem
        · exact totalDegreeSpace_mono (show n i + (m-1) ≤ n i+m-1 by omega)
            (totalDegree_mul_mem (hf i) ih.1)
    · intro h
      rw [hz i (by omega), ih.2 (by omega), zero_mul, mul_zero, add_zero]

theorem directional_monomial_mem (v : E d) (a : Exponent d k) :
    directional v (monomial a) ∈ totalDegreeSpace d (k-1) := by
  let n := exponent a
  let f := fun i : Fin d => (fun x : E d => x i) ^ n i
  have hf (i : Fin d) : f i ∈ totalDegreeSpace d (n i) := by
    simpa only [one_mul] using totalDegree_pow_mem (coordinate_mem d i) (n i)
  have hz (i : Fin d) (h : n i = 0) : directional v (f i) = 0 := by
    simp only [f,h,pow_zero]
    exact directional_const v 1
  have hd (i : Fin d) : directional v (f i) ∈ totalDegreeSpace d (n i-1) := by
    cases h : n i with
    | zero => rw [hz i h]; exact (totalDegreeSpace d _).zero_mem
    | succ m => simpa [f,h] using directional_coordinate_pow_mem v i m
  have he : monomial a = ∏ i, f i := by
    funext x
    simp [monomial, f, n, Finset.prod_apply, Pi.pow_apply]
  rw [he]
  exact totalDegreeSpace_mono (Nat.sub_le_sub_right (exponent_sum_le a) 1)
    (directional_prod_degree v Finset.univ n f hf hd hz).1

theorem directional_totalDegree_mem (v : E d) {f : E d → ℝ}
    (hf : f ∈ totalDegreeSpace d k) : directional v f ∈ totalDegreeSpace d (k-1) := by
  obtain ⟨c,rfl⟩ := (mem_totalDegreeSpace_iff f).mp hf
  rw [eval_eq_sum_smul, directional_sum v Finset.univ (fun a => c a • monomial a)]
  · apply Submodule.sum_mem
    intro a ha
    rw [directional_smul v (c a) ((monomial_contDiff a).differentiable (by simp))]
    exact (totalDegreeSpace d (k-1)).smul_mem _ (directional_monomial_mem v a)
  · intro a
    exact ((totalDegree_contDiff ((totalDegreeSpace d k).smul_mem _ (monomial_mem a))).differentiable (by simp))

/-- A vanishing gradient on a nonempty open set forces a constant polynomial
on the entire space. All directions are treated separately, not by an
uncountable intersection of almost-everywhere events. -/
theorem totalDegree_constant_of_fderiv_zero_on_open {f : E d → ℝ}
    (hf : f ∈ totalDegreeSpace d k) {U : Set (E d)} (hU : IsOpen U)
    (hne : U.Nonempty) (hz : ∀ x ∈ U, fderiv ℝ f x = 0) : ∀ x, f x = f 0 := by
  have hd (v : E d) : directional v f = 0 := by
    apply totalDegree_eq_zero_of_eqOn_open (directional_totalDegree_mem v hf) hU hne
    intro x hx
    simp [directional, hz x hx]
  have hzero (x : E d) : fderiv ℝ f x = 0 := by
    ext v
    exact congrFun (hd v) x
  intro x
  have hdif : Differentiable ℝ f := (totalDegree_contDiff hf).differentiable (by simp)
  have hmean := (convex_segment (0 : E d) x).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hdif z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => show ‖fderiv ℝ f z‖ ≤ (0 : ℝ) by rw [hzero, norm_zero])
    (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)
  rw [zero_mul] at hmean
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hmean (norm_nonneg _)))

end RitzPk
