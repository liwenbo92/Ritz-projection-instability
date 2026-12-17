import RitzPk.Polynomial.FiniteTotalDegree

/-! Degree-one equality and substitution by a genuine affine map. These
are identities of actual functions, prior to taking restricted AE classes. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev
open scoped BigOperators

variable {d : ℕ}

/-- The old constant + continuous-linear-functional representation. -/
def affineFunctionLinear (d : ℕ) : AffineP1Parameters d →ₗ[ℝ] (E d → ℝ) where
  toFun p x := p.1 + p.2 x
  map_add' p q := by
    funext x
    change p.1 + q.1 + (p.2 x + q.2 x) = (p.1 + p.2 x) + (q.1 + q.2 x)
    ring
  map_smul' r p := by
    funext x
    change r * p.1 + r * p.2 x = r * (p.1 + p.2 x)
    ring

def affineFunctions (d : ℕ) : Submodule ℝ (E d → ℝ) :=
  LinearMap.range (affineFunctionLinear d)

theorem mem_affineFunctions_iff (f : E d → ℝ) : f ∈ affineFunctions d ↔
    ∃ a : ℝ, ∃ L : E d →L[ℝ] ℝ, (fun x => a + L x) = f := by
  constructor
  · rintro ⟨⟨a,L⟩, h⟩
    exact ⟨a,L,h⟩
  · rintro ⟨a,L,h⟩
    exact ⟨(a,L),h⟩

/-- Every degree-one exponent is zero, or has one unit exponent and all
other entries zero. No total-degree-two mixed coordinate enters P1. -/
theorem exponent_one_cases (a : Exponent d 1) :
    (∀ i, exponent a i = 0) ∨
      ∃ i, exponent a i = 1 ∧ ∀ j, j ≠ i → exponent a j = 0 := by
  classical
  by_cases h : ∀ i, exponent a i = 0
  · exact Or.inl h
  · push_neg at h
    obtain ⟨i, hi⟩ := h
    have hsum := exponent_sum_le a
    have hle : exponent a i ≤ ∑ j, exponent a j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (exponent a j)) (Finset.mem_univ i)
    have hone : exponent a i = 1 := by omega
    refine Or.inr ⟨i, hone, ?_⟩
    intro j hji
    have hrest : (∑ t ∈ (Finset.univ : Finset (Fin d)).erase i, exponent a t) + exponent a i =
        ∑ t, exponent a t := Finset.sum_erase_add _ _ (Finset.mem_univ i)
    have hjle : exponent a j ≤ ∑ t ∈ (Finset.univ : Finset (Fin d)).erase i, exponent a t :=
      Finset.single_le_sum (fun t _ => Nat.zero_le (exponent a t))
        (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    omega

theorem monomial_one_affine (a : Exponent d 1) : monomial a ∈ affineFunctions d := by
  rcases exponent_one_cases a with hz | ⟨i, hi, hzero⟩
  · apply (mem_affineFunctions_iff _).mpr
    refine ⟨1, 0, ?_⟩
    funext x
    simp [monomial, hz]
  · apply (mem_affineFunctions_iff _).mpr
    refine ⟨0, PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i, ?_⟩
    rw [monomial_eq_coordinate a i hi hzero]
    funext x
    simp [PiLp.proj_apply]

theorem affine_mem_totalDegree_one (a : ℝ) (L : E d →L[ℝ] ℝ) :
    (fun x => a + L x) ∈ totalDegreeSpace d 1 := by
  have hsum (x : E d) : (∑ i, x i • EuclideanSpace.basisFun (Fin d) ℝ i) = x := by
    simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
  have he : (fun x => a + L x) = (fun _ : E d => a) +
      ∑ i, L (EuclideanSpace.basisFun (Fin d) ℝ i) • (fun x : E d => x i) := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
    calc
      L x = L (∑ i, x i • EuclideanSpace.basisFun (Fin d) ℝ i) := congrArg L (hsum x).symm
      _ = ∑ i, L (EuclideanSpace.basisFun (Fin d) ℝ i) * x i := by
        simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [he]
  apply (totalDegreeSpace d 1).add_mem (const_mem d 1 a)
  apply Submodule.sum_mem
  intro i hi
  exact (totalDegreeSpace d 1).smul_mem _ (coordinate_mem d i)

theorem totalDegree_one_eq_affine (d : ℕ) : totalDegreeSpace d 1 = affineFunctions d := by
  apply le_antisymm
  · intro f hf
    obtain ⟨c, rfl⟩ := (mem_totalDegreeSpace_iff f).mp hf
    rw [eval_eq_sum_smul]
    apply Submodule.sum_mem
    intro a ha
    exact (affineFunctions d).smul_mem _ (monomial_one_affine a)
  · intro f hf
    obtain ⟨a,L,rfl⟩ := (mem_affineFunctions_iff f).mp hf
    exact affine_mem_totalDegree_one a L

theorem affine_coordinate_mem {e : ℕ} (A : E e →ᵃ[ℝ] E d) (i : Fin d) :
    (fun x => A x i) ∈ totalDegreeSpace e 1 := by
  let L : E e →L[ℝ] ℝ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).comp A.linear.toContinuousLinearMap
  have he : (fun x => A x i) = fun x => A 0 i + L x := by
    funext x
    have hx : A x = A 0 + A.linear x := by
      simpa only [Pi.add_apply, add_comm] using congrFun A.decomp x
    rw [hx] <;> rfl
  rw [he]
  exact affine_mem_totalDegree_one _ _

private theorem finiteProduct_apply {e : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → E e → ℝ) (x : E e) : (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih => simp only [Finset.prod_insert hi, Pi.mul_apply, ih]

private theorem functionPow_apply {e : ℕ} (f : E e → ℝ) (n : ℕ) (x : E e) :
    (f^n) x = f x ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ, Pi.mul_apply, ih]

/-- Total degree is preserved under arbitrary affine substitution, also
between different physical dimensions. -/
theorem totalDegree_comp_affine {e k : ℕ} {f : E d → ℝ}
    (hf : f ∈ totalDegreeSpace d k) (A : E e →ᵃ[ℝ] E d) :
    (fun x => f (A x)) ∈ totalDegreeSpace e k := by
  obtain ⟨c, rfl⟩ := (mem_totalDegreeSpace_iff f).mp hf
  have hm (a : Exponent d k) : (fun x => monomial a (A x)) ∈ totalDegreeSpace e k := by
    have hpower (i : Fin d) : ((fun x => A x i) ^ exponent a i) ∈
        totalDegreeSpace e (exponent a i) := by
      simpa only [one_mul] using totalDegree_pow_mem (affine_coordinate_mem A i) (exponent a i)
    have hp := totalDegree_prod_mem Finset.univ (exponent a)
      (fun i => (fun x => A x i) ^ exponent a i) hpower
    apply totalDegreeSpace_mono (exponent_sum_le a)
    have he : (fun x => monomial a (A x)) =
        ∏ i : Fin d, (fun x => A x i) ^ exponent a i := by
      funext x
      simp only [monomial, finiteProduct_apply, functionPow_apply]
    rw [he]
    exact hp
  have he : (fun x => evalPolynomial c (A x)) = ∑ a, c a • (fun x => monomial a (A x)) := by
    funext x
    simp [evalPolynomial, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  apply Submodule.sum_mem
  intro a ha
  exact (totalDegreeSpace e k).smul_mem _ (hm a)

/-- Both directions, with actual inverse identities rather than a claim
that arbitrary nonlinear mapped P1 functions are physically affine. -/
theorem totalDegree_comp_affine_iff {k : ℕ} (A : E d →ᵃ[ℝ] E d)
    (B : E d →ᵃ[ℝ] E d) (hAB : ∀ x, A (B x) = x) (f : E d → ℝ) :
    (fun x => f (A x)) ∈ totalDegreeSpace d k ↔ f ∈ totalDegreeSpace d k := by
  constructor
  · intro h
    have hb := totalDegree_comp_affine h B
    simpa only [hAB] using hb
  · intro h
    exact totalDegree_comp_affine h A

/-- At degree one the derivative is literally the trusted continuous
linear functional, not a coordinate norm or a replacement physical metric. -/
theorem affine_fderiv (a : ℝ) (L : E d →L[ℝ] ℝ) (x : E d) :
    fderiv ℝ (fun y => a + L y) x = L := by
  exact (L.hasFDerivAt.const_add a).fderiv

end RitzPk
