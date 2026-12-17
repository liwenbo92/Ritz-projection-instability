import RitzMain.Analysis.FullAffineP1Space

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev
open scoped BigOperators ContDiff

/-- All natural multi-indices of total degree at most k, with a finite
ambient coding type. The extra bound on individual entries is redundant. -/
abbrev Exponent (d k : ℕ) := {a : Fin d → Fin (k + 1) // ∑ i, (a i : ℕ) ≤ k}

def exponent {d k : ℕ} (a : Exponent d k) (i : Fin d) : ℕ := (a.val i).val

theorem exponent_sum_le {d k : ℕ} (a : Exponent d k) : ∑ i, exponent a i ≤ k := a.property

/-- Conversely every natural multi-index with the total-degree bound is
represented. This establishes exact coverage, not just finiteness. -/
def exponentOfNat {d k : ℕ} (a : Fin d → ℕ) (ha : ∑ i, a i ≤ k) : Exponent d k :=
  ⟨fun i => ⟨a i, Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)).trans ha)⟩, ha⟩

@[simp] theorem exponent_exponentOfNat {d k : ℕ} (a : Fin d → ℕ) (ha : ∑ i, a i ≤ k)
    (i : Fin d) : exponent (exponentOfNat a ha) i = a i := rfl

abbrev Coefficients (d k : ℕ) := Exponent d k → ℝ

def monomial {d k : ℕ} (a : Exponent d k) (x : E d) : ℝ :=
  ∏ i, (x i) ^ exponent a i

def evalPolynomial {d k : ℕ} (c : Coefficients d k) (x : E d) : ℝ :=
  ∑ a, c a * monomial a x

def polynomialEvalLinear (d k : ℕ) : Coefficients d k →ₗ[ℝ] (E d → ℝ) where
  toFun := evalPolynomial
  map_add' a b := by
    funext x
    change (∑ i, (a i + b i) * monomial i x) = _
    simp only [add_mul, Finset.sum_add_distrib, Pi.add_apply, evalPolynomial]
  map_smul' r a := by
    funext x
    change (∑ i, (r * a i) * monomial i x) = r * (∑ i, a i * monomial i x)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

/-- The full space of polynomial functions. Coefficient uniqueness is not
assumed; it will be established for traces on nondegenerate cells later. -/
def totalDegreeSpace (d k : ℕ) : Submodule ℝ (E d → ℝ) :=
  LinearMap.range (polynomialEvalLinear d k)

theorem mem_totalDegreeSpace_iff {d k : ℕ} (f : E d → ℝ) :
    f ∈ totalDegreeSpace d k ↔ ∃ c : Coefficients d k, evalPolynomial c = f := Iff.rfl

theorem totalDegreeSpace_finiteDimensional (d k : ℕ) :
    FiniteDimensional ℝ (totalDegreeSpace d k) := by
  unfold totalDegreeSpace
  infer_instance

theorem monomial_mem {d k : ℕ} (a : Exponent d k) : monomial a ∈ totalDegreeSpace d k := by
  classical
  apply (mem_totalDegreeSpace_iff _).mpr
  refine ⟨fun b => if b = a then 1 else 0, ?_⟩
  funext x
  unfold evalPolynomial
  rw [Finset.sum_eq_single a]
  · simp
  · intro b hb hba
    simp [hba]
  · simp

theorem const_mem (d k : ℕ) (c : ℝ) : (fun _ : E d => c) ∈ totalDegreeSpace d k := by
  let a : Exponent d k := exponentOfNat (fun _ : Fin d => 0) (by simp)
  have h := (totalDegreeSpace d k).smul_mem c (monomial_mem a)
  have he : c • monomial a = (fun _ : E d => c) := by
    funext x
    simp [a, monomial, Pi.smul_apply, smul_eq_mul]
  rwa [he] at h

def coordinateIndex (d : ℕ) (i : Fin d) : Exponent d 1 := by
  classical
  exact exponentOfNat (fun j => if j = i then 1 else 0) (by simp)

@[simp] theorem exponent_coordinateIndex {d : ℕ} (i j : Fin d) :
    exponent (coordinateIndex d i) j = if j = i then 1 else 0 := by
  classical
  simp [coordinateIndex, exponentOfNat, exponent]

/-- Product with precisely one unit exponent. -/
theorem monomial_eq_coordinate {d k : ℕ} (a : Exponent d k) (i : Fin d)
    (hi : exponent a i = 1) (hzero : ∀ j, j ≠ i → exponent a j = 0) :
    monomial a = fun x => x i := by
  classical
  funext x
  unfold monomial
  rw [Finset.prod_eq_single i]
  · simp [hi]
  · intro j hj hji
    simp [hzero j hji]
  · simp

theorem coordinate_mem (d : ℕ) (i : Fin d) : (fun x : E d => x i) ∈ totalDegreeSpace d 1 := by
  have h := monomial_mem (coordinateIndex d i)
  rw [monomial_eq_coordinate (coordinateIndex d i) i (by simp)
    (fun j hj => by simp [hj])] at h
  exact h

/-- Closure under finite sums of scaled monomials is explicit. -/
theorem eval_eq_sum_smul {d k : ℕ} (c : Coefficients d k) :
    evalPolynomial c = ∑ a, c a • monomial a := by
  funext x
  simp [evalPolynomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem totalDegreeSpace_mono {d k l : ℕ} (hkl : k ≤ l) :
    totalDegreeSpace d k ≤ totalDegreeSpace d l := by
  rintro f ⟨c, rfl⟩
  change evalPolynomial c ∈ totalDegreeSpace d l
  rw [eval_eq_sum_smul]
  apply Submodule.sum_mem
  intro a ha
  let b : Exponent d l := exponentOfNat (exponent a) ((exponent_sum_le a).trans hkl)
  have hb : monomial b = monomial a := by
    funext x
    simp [b, monomial]
  apply (totalDegreeSpace d l).smul_mem
  rw [← hb]
  exact monomial_mem b

theorem monomial_mul_mem {d k l : ℕ} (a : Exponent d k) (b : Exponent d l) :
    monomial a * monomial b ∈ totalDegreeSpace d (k+l) := by
  let c : Exponent d (k+l) := exponentOfNat (fun i => exponent a i + exponent b i) (by
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (exponent_sum_le a) (exponent_sum_le b))
  have he : monomial c = monomial a * monomial b := by
    funext x
    simp [c, monomial, pow_add, Finset.prod_mul_distrib, Pi.mul_apply]
  rw [← he]
  exact monomial_mem c

theorem totalDegree_mul_mem {d k l : ℕ} {f g : E d → ℝ}
    (hf : f ∈ totalDegreeSpace d k) (hg : g ∈ totalDegreeSpace d l) :
    f * g ∈ totalDegreeSpace d (k+l) := by
  obtain ⟨a, rfl⟩ := (mem_totalDegreeSpace_iff f).mp hf
  obtain ⟨b, rfl⟩ := (mem_totalDegreeSpace_iff g).mp hg
  have he : evalPolynomial a * evalPolynomial b =
      ∑ i, ∑ j, (a i * b j) • (monomial i * monomial j) := by
    funext x
    simp only [evalPolynomial, Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.sum_mem
  intro j hj
  exact (totalDegreeSpace d (k+l)).smul_mem _ (monomial_mul_mem i j)

/-- Affine substitution uses the complete sum-of-degrees bound, including
constant and lower-degree terms. -/
theorem totalDegree_prod_mem {d : ℕ} {ι : Type*} (s : Finset ι) (n : ι → ℕ)
    (f : ι → E d → ℝ) (hf : ∀ i, f i ∈ totalDegreeSpace d (n i)) :
    (∏ i ∈ s, f i) ∈ totalDegreeSpace d (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact const_mem d 0 1
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi, Finset.sum_insert hi] using totalDegree_mul_mem (hf i) ih

theorem totalDegree_pow_mem {d k : ℕ} {f : E d → ℝ} (hf : f ∈ totalDegreeSpace d k) (n : ℕ) :
    f ^ n ∈ totalDegreeSpace d (k*n) := by
  induction n with
  | zero => rw [pow_zero, Nat.mul_zero]; exact const_mem d 0 1
  | succ n ih =>
    simpa only [pow_succ, Nat.mul_succ] using totalDegree_mul_mem ih hf

private theorem contDiff_product {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → E d → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : E d => (1 : ℝ)))
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (hf i).mul ih

private theorem contDiff_sum {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → E d → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : E d => (0 : ℝ)))
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i).add ih

theorem coordinate_contDiff (d : ℕ) (i : Fin d) : ContDiff ℝ ∞ (fun x : E d => x i) := by
  exact
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff :
      ContDiff ℝ ∞ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i))

theorem monomial_contDiff {d k : ℕ} (a : Exponent d k) : ContDiff ℝ ∞ (monomial a) := by
  unfold monomial
  exact contDiff_product Finset.univ _ (fun i => (coordinate_contDiff d i).pow _)

theorem evalPolynomial_contDiff {d k : ℕ} (c : Coefficients d k) :
    ContDiff ℝ ∞ (evalPolynomial c) := by
  unfold evalPolynomial
  exact contDiff_sum Finset.univ _ (fun a => contDiff_const.mul (monomial_contDiff a))

theorem totalDegree_contDiff {d k : ℕ} {f : E d → ℝ} (hf : f ∈ totalDegreeSpace d k) :
    ContDiff ℝ ∞ f := by
  obtain ⟨c, rfl⟩ := (mem_totalDegreeSpace_iff f).mp hf
  exact evalPolynomial_contDiff c

end RitzPk
