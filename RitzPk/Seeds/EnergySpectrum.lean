import RitzPk.Seeds.NormalSeparator
import RitzPk.Seeds.DeterminantSpectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

/-- Construct energy-orthonormal coordinates from the positive form,
with a prescribed energy-unit first vector.  The resulting statement is
algebraic; the locally constructed norm does not escape the proof. -/
theorem actionOrthonormalBasis_exists (S : RealAction X)
    (hs : actionSymmetric S) (hS : actionPositive S)
    (n : ℕ) (hn : Module.finrank ℝ X = n+1) (v : X) (hv : S v v = 1) :
    ∃ b : Module.Basis (Fin (n+1)) ℝ X, b 0 = v ∧
      (∀ i x, b.repr x i = S (b i) x) ∧ (∀ i, S (b i) (b i) = 1) := by
  classical
  letI cd : InnerProductSpace.Core ℝ X := {
    inner := fun x y => S x y
    conj_inner_symm := by intro x y; simpa using hs y x
    re_inner_nonneg := by intro x; exact actionPositive_psd S hS x
    add_left := by intro x y z; simp only [map_add,LinearMap.add_apply]
    smul_left := by intro x y r; simp [map_smul,LinearMap.smul_apply,smul_eq_mul]
    definite := by
      intro x hx
      by_contra hne
      exact (ne_of_gt (hS x hne)) hx }
  letI : NormedAddCommGroup X := cd.toNormedAddCommGroup
  letI : InnerProductSpace ℝ X :=
    InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ X)
  have hvon : Orthonormal ℝ (({0} : Set (Fin (n+1))).restrict (fun _ => v)) := by
    apply orthonormal_iff_ite.mpr
    intro i j
    have hij : i = j := Subtype.ext
      ((Set.mem_singleton_iff.mp i.property).trans (Set.mem_singleton_iff.mp j.property).symm)
    subst j
    change S v v = if i = i then 1 else 0
    simpa using hv
  obtain ⟨b,hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simpa using hn) hvon
  refine ⟨b.toBasis,?_,?_,?_⟩
  · simpa only [OrthonormalBasis.coe_toBasis] using hb 0 (by simp)
  · intro i x
    rw [OrthonormalBasis.coe_toBasis_repr_apply,b.repr_apply_apply]
    change S (b i) x = S (b.toBasis i) x
    rw [OrthonormalBasis.coe_toBasis]
  · intro i
    rw [OrthonormalBasis.coe_toBasis]
    exact b.inner_eq_one i

private theorem norm_le_of_square_le (a C : ℝ) (hC : 0 ≤ C) (ha : a^2 ≤ C^2) :
    ‖a‖ ≤ C := by
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg a) hC).mp
  simpa only [sq_abs] using ha

/-- Complete finite-dimensional spectral implication.  The first row
comes from the normalized separator, while all other rows are controlled
by the actual operator-energy bound in the same positive form. -/
theorem energy_expandingPair_of_row (M : Module.End ℝ X) (S : RealAction X)
    (hs : actionSymmetric S) (hS : actionPositive S)
    (f : Module.Dual ℝ X) (hf : f ≠ 0)
    (n : ℕ) (hn : Module.finrank ℝ X = n+1)
    (W ε C : ℝ) (hW : 1 < W) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hrow : ∀ x, (energyNormalizedRow S hS f (M x-W • x))^2 ≤ ε^2*S x x)
    (hM : ∀ x, S (M x) (M x) ≤ C^2*S x x)
    (hgap : (Nat.factorial (n+1) : ℝ)*ε*(W+C)^n < (W-1)^(n+1)) :
    Nonempty (ExpandingPair M) := by
  classical
  obtain ⟨b,hb₀,hcoord,hunit⟩ := actionOrthonormalBasis_exists S hs hS n hn
    (energyNormalizedVector S hS f) (energyNormalizedVector_unit S hS f hf)
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := LinearMap.toMatrix b b M
  have hentry (i j : Fin (n+1)) : A i j = S (b i) (M (b j)) := by
    exact (LinearMap.toMatrix_apply b b M i j).trans (hcoord i _)
  have hdelta (i j : Fin (n+1)) :
      S (b i) (b j) = if i = j then 1 else 0 := by
    rw [← hcoord]
    simp [Finsupp.single_apply,eq_comm]
  have hshift (i j : Fin (n+1)) :
      (Matrix.scalar (Fin (n+1)) W-A) i j = S (b i) (W • b j-M (b j)) := by
    simp only [Matrix.sub_apply,Matrix.scalar_apply,Matrix.diagonal_apply,hentry,
      map_sub,map_smul,smul_eq_mul,hdelta]
    split_ifs <;> ring
  have hsmall (j : Fin (n+1)) :
      ‖(Matrix.scalar (Fin (n+1)) W-A) 0 j‖ ≤ ε := by
    have he : (Matrix.scalar (Fin (n+1)) W-A) 0 j =
        -energyNormalizedRow S hS f (M (b j)-W • b j) := by
      rw [hshift,hb₀,show W • b j-M (b j) = -(M (b j)-W • b j) by abel,
        map_neg,energyNormalized_pairing]
    have hh := hrow (b j)
    rw [hunit,mul_one] at hh
    rw [he,norm_neg]
    exact norm_le_of_square_le _ ε hε hh
  have hbound (i j : Fin (n+1)) : ‖A i j‖ ≤ C := by
    have hc := action_cauchy_sq S hs (actionPositive_psd S hS) (b i) (M (b j))
    rw [hunit,one_mul] at hc
    have hm := hM (b j)
    rw [hunit,mul_one] at hm
    rw [hentry]
    exact norm_le_of_square_le _ C hC (hc.trans hm)
  have hW₀ : 0 ≤ W := by linarith
  have hrest (i j : Fin (n+1)) (hi : i ≠ 0) :
      ‖(Matrix.scalar (Fin (n+1)) W-A) i j‖ ≤ W+C := by
    have hscalar : ‖Matrix.scalar (Fin (n+1)) W i j‖ ≤ W := by
      by_cases hij : i = j
      · simp [Matrix.scalar,Matrix.diagonal,hij,Real.norm_eq_abs,abs_of_nonneg hW₀]
      · simp [Matrix.scalar,Matrix.diagonal,hij,hW₀]
    exact (norm_sub_le _ _).trans (add_le_add hscalar (hbound i j))
  obtain ⟨z,v,hv,hAv,hgain⟩ := real_matrix_expanding_of_small_row A 0 W ε (W+C)
    hW hε (add_nonneg hW₀ hC) hsmall hrest (by simpa using hgap)
  exact expandingPair_of_matrix_eigenvector b M z v hv hAv hgain

variable {H : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]

/-- A single fixed material constant works with every subsequent
positive energy form satisfying the displayed physical estimates.
This is the algebraic separator--determinant implication, not a claim
that the positive-junction material network has been constructed. -/
theorem normal_gap_spectral_threshold (N : RealAction H)
    (hNs : actionSymmetric N) (hNp : actionPSD N) (A : H →ₗ[ℝ] X) (e : X)
    (hexclude : e ∉ (LinearMap.ker N).map A)
    (n : ℕ) (hn : Module.finrank ℝ X = n+1)
    (W C Ce : ℝ) (hW : 1 < W) (hC : 0 ≤ C) (hCe : 0 ≤ Ce) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧
      ∀ (h : ℝ) (S : RealAction X) (hs : actionSymmetric S)
        (hS : actionPositive S) (U : X →ₗ[ℝ] H) (M : Module.End ℝ X),
      0 ≤ h → S e e ≤ Ce →
      (∀ x, A (U x) = M x-W • x) →
      (∀ x, N (U x) (U x) ≤ h*S x x) →
      (∀ x, S (M x) (M x) ≤ C^2*S x x) →
      (Nat.factorial (n+1) : ℝ)*Real.sqrt (Cf*Ce*h)*(W+C)^n < (W-1)^(n+1) →
      Nonempty (ExpandingPair M) := by
  obtain ⟨f,Cf,hfe,hCf,hsep⟩ := normal_separator_exists N hNs hNp A e hexclude
  refine ⟨Cf,hCf,?_⟩
  intro h S hs hS U M hh he hidentity hnormal hM hgap
  have hf : f ≠ 0 := by intro hz; rw [hz] at hfe; norm_num at hfe
  apply energy_expandingPair_of_row M S hs hS f hf n hn W (Real.sqrt (Cf*Ce*h)) C
    hW (Real.sqrt_nonneg _) hC _ hM hgap
  intro x
  rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hCf hCe) hh)]
  exact normalized_normalResidual_row N A U M S hs hS f e W h Cf Ce hh hCf
    hfe he hsep hidentity hnormal x

/-- A strictly positive, conservative compression budget.  The extra
one in the denominator includes the zero-separator-cost case without a
division by Cf. -/
def normalCompressionBudget (K D B : ℝ) : ℝ := (D/(2*K))^2/(B+1)

theorem normalCompressionBudget_pos (K D B : ℝ)
    (hK : 0 < K) (hD : 0 < D) (hB : 0 ≤ B) :
    0 < normalCompressionBudget K D B := by
  unfold normalCompressionBudget
  exact div_pos (sq_pos_of_pos (div_pos hD (by positivity))) (by linarith)

theorem normalCompressionBudget_satisfies (K D B h : ℝ)
    (hK : 0 < K) (hD : 0 < D) (hB : 0 ≤ B)
    (hh : 0 ≤ h) (hsmall : h < normalCompressionBudget K D B) :
    K*Real.sqrt (B*h) < D := by
  have hB₁ : 0 < B+1 := by linarith
  have hbudget : (B+1)*normalCompressionBudget K D B = (D/(2*K))^2 := by
    unfold normalCompressionBudget
    field_simp [hB₁.ne'] <;> ring
  have hsquare : B*h < (D/(2*K))^2 := by
    calc
      _ ≤ (B+1)*h := by nlinarith
      _ < (B+1)*normalCompressionBudget K D B := mul_lt_mul_of_pos_left hsmall hB₁
      _ = _ := hbudget
  have hhalf : 0 < D/(2*K) := div_pos hD (by positivity)
  have hsqrt : Real.sqrt (B*h) < D/(2*K) := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg _) hhalf.le).mp
    rw [Real.sq_sqrt (mul_nonneg hB hh)]
    exact hsquare
  have hcancel : K*(D/(2*K)) = D/2 := by
    field_simp [hK.ne'] <;> ring
  calc
    _ < K*(D/(2*K)) := mul_lt_mul_of_pos_left hsqrt hK
    _ = D/2 := hcancel
    _ < D := by linarith

/-- The normal-gap algebra produces an actual positive interval of
compression parameters.  Physical forms and lifts must still be
constructed at a chosen parameter in this interval. -/
theorem normal_gap_spectral_interval (N : RealAction H)
    (hNs : actionSymmetric N) (hNp : actionPSD N) (A : H →ₗ[ℝ] X) (e : X)
    (hexclude : e ∉ (LinearMap.ker N).map A)
    (n : ℕ) (hn : Module.finrank ℝ X = n+1)
    (W C Ce : ℝ) (hW : 1 < W) (hC : 0 ≤ C) (hCe : 0 ≤ Ce) :
    ∃ Cf δ : ℝ, 0 ≤ Cf ∧ 0 < δ ∧
      ∀ (h : ℝ) (S : RealAction X) (hs : actionSymmetric S)
        (hS : actionPositive S) (U : X →ₗ[ℝ] H) (M : Module.End ℝ X),
      0 < h → h < δ → S e e ≤ Ce →
      (∀ x, A (U x) = M x-W • x) →
      (∀ x, N (U x) (U x) ≤ h*S x x) →
      (∀ x, S (M x) (M x) ≤ C^2*S x x) → Nonempty (ExpandingPair M) := by
  obtain ⟨Cf,hCf,hthreshold⟩ := normal_gap_spectral_threshold N hNs hNp A e
    hexclude n hn W C Ce hW hC hCe
  let K : ℝ := (Nat.factorial (n+1) : ℝ)*(W+C)^n
  let D : ℝ := (W-1)^(n+1)
  have hK : 0 < K := by
    have hf : 0 < (Nat.factorial (n+1) : ℝ) := by exact_mod_cast Nat.factorial_pos (n+1)
    exact mul_pos hf (pow_pos (by linarith) _)
  have hD : 0 < D := pow_pos (by linarith) _
  have hB : 0 ≤ Cf*Ce := mul_nonneg hCf hCe
  refine ⟨Cf,normalCompressionBudget K D (Cf*Ce),hCf,
    normalCompressionBudget_pos K D (Cf*Ce) hK hD hB,?_⟩
  intro h S hs hS U M hh hsmall he hidentity hnormal hM
  apply hthreshold h S hs hS U M hh.le he hidentity hnormal hM
  have hg := normalCompressionBudget_satisfies K D (Cf*Ce) h hK hD hB hh.le hsmall
  simpa only [K,D,mul_assoc,mul_left_comm,mul_comm] using hg

end RitzPk
