import RitzPk.Analysis.WeakHarmonicPolynomial
import RitzPk.Polynomial.CoefficientUniqueness
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators ContDiff

variable {d k : ℕ}

def formalPolynomialFunction (P : MvPolynomial (Fin d) ℝ) : E d → ℝ :=
  fun x => MvPolynomial.eval (fun i => x i) P

@[simp] theorem formalPolynomialFunction_C (a : ℝ) :
    formalPolynomialFunction (MvPolynomial.C a : MvPolynomial (Fin d) ℝ) =
      fun _ => a := by
  funext x
  simp [formalPolynomialFunction]

@[simp] theorem formalPolynomialFunction_X (i : Fin d) :
    formalPolynomialFunction (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) =
      fun x => x i := by
  funext x
  simp [formalPolynomialFunction]

@[simp] theorem formalPolynomialFunction_add (P Q : MvPolynomial (Fin d) ℝ) :
    formalPolynomialFunction (P + Q) =
      formalPolynomialFunction P + formalPolynomialFunction Q := by
  funext x
  simp [formalPolynomialFunction]

@[simp] theorem formalPolynomialFunction_mul (P Q : MvPolynomial (Fin d) ℝ) :
    formalPolynomialFunction (P * Q) =
      formalPolynomialFunction P * formalPolynomialFunction Q := by
  funext x
  simp [formalPolynomialFunction]

theorem formalPolynomialFunction_contDiff (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (formalPolynomialFunction P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [formalPolynomialFunction_C] using
      (contDiff_const : ContDiff ℝ ∞ (fun _ : E d => a))
  | add P Q hP hQ => simpa only [formalPolynomialFunction_add] using! hP.add hQ
  | mul_X P i hP =>
    simpa only [formalPolynomialFunction_mul, formalPolynomialFunction_X] using!
      hP.mul (coordinate_contDiff d i)

/-- Formal partial differentiation is identified with a real physical
directional derivative.  This bridge is proved by polynomial induction. -/
theorem directional_formalPolynomialFunction (P : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    directional (EuclideanSpace.basisFun (Fin d) ℝ i) (formalPolynomialFunction P) =
      formalPolynomialFunction (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [formalPolynomialFunction_C, directional_const, MvPolynomial.pderiv_C]
    funext x
    simp [formalPolynomialFunction]
  | add P Q hP hQ =>
    rw [formalPolynomialFunction_add, directional_add _
      ((formalPolynomialFunction_contDiff P).differentiable (by simp))
      ((formalPolynomialFunction_contDiff Q).differentiable (by simp)), hP, hQ]
    simp only [map_add, formalPolynomialFunction_add]
  | mul_X P j hP =>
    rw [formalPolynomialFunction_mul, formalPolynomialFunction_X, directional_mul _
      ((formalPolynomialFunction_contDiff P).differentiable (by simp))
      ((coordinate_contDiff d j).differentiable (by simp)), hP, directional_coordinate]
    rw [MvPolynomial.pderiv_mul, formalPolynomialFunction_add,
      formalPolynomialFunction_mul, formalPolynomialFunction_X,
      formalPolynomialFunction_mul]
    funext x
    by_cases hij : j = i
    · subst j
      simp [MvPolynomial.pderiv_X_self, formalPolynomialFunction,
        EuclideanSpace.basisFun_apply]
    · simp [MvPolynomial.pderiv_X_of_ne hij, formalPolynomialFunction,
        EuclideanSpace.basisFun_apply, hij, Ne.symm hij]

def formalLaplacian (P : MvPolynomial (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)

theorem formalLaplacian_evaluation (P : MvPolynomial (Fin d) ℝ) :
    formalPolynomialFunction (formalLaplacian P) =
      polynomialLaplacian (formalPolynomialFunction P) := by
  unfold polynomialLaplacian basisLaplacian
  simp_rw [directional_formalPolynomialFunction]
  funext x
  simp [formalPolynomialFunction, formalLaplacian, map_sum]

theorem formalLaplacian_eq_zero_of_evaluation (P : MvPolynomial (Fin d) ℝ)
    (hP : polynomialLaplacian (formalPolynomialFunction P) = 0) :
    formalLaplacian P = 0 := by
  apply MvPolynomial.funext
  intro x
  have h := congrFun ((formalLaplacian_evaluation P).trans hP) (WithLp.toLp 2 x)
  simpa [formalPolynomialFunction] using h

/-- Literal constant-normal-power coefficient layer, embedded in the
same polynomial ring.  Its evaluation is the complete hyperplane trace. -/
def normalTracePolynomial (i : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ a ∈ P.support, if a i = 0 then MvPolynomial.monomial a (P.coeff a) else 0

theorem normalTracePolynomial_coeff (i : Fin d) (P : MvPolynomial (Fin d) ℝ)
    (a : Fin d →₀ ℕ) :
    (normalTracePolynomial i P).coeff a = if a i = 0 then P.coeff a else 0 := by
  classical
  unfold normalTracePolynomial
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single a]
  · split_ifs <;> simp_all
  · intro b hb hba
    by_cases hb0 : b i = 0
    · simp [hb0, MvPolynomial.coeff_monomial, hba]
    · simp [hb0]
  · intro ha
    have hz : P.coeff a = 0 := by
      by_contra hn
      exact ha (MvPolynomial.mem_support_iff.mpr hn)
    simp [hz]

theorem normalTracePolynomial_eval (i : Fin d) (P : MvPolynomial (Fin d) ℝ)
    (x : Fin d → ℝ) :
    MvPolynomial.eval x (normalTracePolynomial i P) =
      MvPolynomial.eval (Function.update x i 0) P := by
  classical
  calc
    MvPolynomial.eval x (normalTracePolynomial i P) =
        ∑ a ∈ P.support, if a i = 0 then
          P.coeff a * ∏ j ∈ a.support, x j ^ a j else 0 := by
      unfold normalTracePolynomial
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro a ha
      split_ifs <;> simp [MvPolynomial.eval_monomial, Finsupp.prod]
    _ = MvPolynomial.eval (Function.update x i 0) P := by
      rw [MvPolynomial.eval_eq]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases ha0 : a i = 0
      · rw [if_pos ha0]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        by_cases hji : j = i
        · subst j
          simp [ha0]
        · simp [Function.update_of_ne hji]
      · rw [if_neg ha0]
        have hz : (∏ j ∈ a.support, (Function.update x i 0 j) ^ a j) = 0 := by
          apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr ha0)
          simp [ha0]
        rw [hz, mul_zero]

theorem normalTracePolynomial_eq_zero_of_value_zero
    (i : Fin d) (P : MvPolynomial (Fin d) ℝ)
    (hvalue : ∀ x : E d, x i = 0 → formalPolynomialFunction P x = 0) :
    normalTracePolynomial i P = 0 := by
  apply MvPolynomial.funext
  intro x
  rw [normalTracePolynomial_eval, map_zero]
  let y : E d := WithLp.toLp 2 (Function.update x i 0)
  exact hvalue y (by simp [y])

/-- Extract both initial normal layers from the actual value and actual
Frechet normal derivative on the entire hyperplane. -/
theorem first_two_normal_layers_zero
    (i : Fin d) (P : MvPolynomial (Fin d) ℝ)
    (hvalue : ∀ x : E d, x i = 0 → formalPolynomialFunction P x = 0)
    (hnormal : ∀ x : E d, x i = 0 →
      directional (EuclideanSpace.basisFun (Fin d) ℝ i) (formalPolynomialFunction P) x = 0) :
    ∀ a : Fin d →₀ ℕ, a i ≤ 1 → P.coeff a = 0 := by
  classical
  have htrace := normalTracePolynomial_eq_zero_of_value_zero i P hvalue
  have hdtrace : normalTracePolynomial i (MvPolynomial.pderiv i P) = 0 := by
    apply normalTracePolynomial_eq_zero_of_value_zero
    intro x hx
    rw [← directional_formalPolynomialFunction]
    exact hnormal x hx
  intro a ha
  by_cases ha0 : a i = 0
  · have h := congrArg (fun Q : MvPolynomial (Fin d) ℝ => Q.coeff a) htrace
    simpa [normalTracePolynomial_coeff, ha0] using h
  · have ha1 : a i = 1 := by omega
    let c : Fin d →₀ ℕ := a - Finsupp.single i 1
    have hc0 : c i = 0 := by simp [c, ha1]
    have hca : c + Finsupp.single i 1 = a := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [c, ha1]
      · simp [c, hji, Ne.symm hji]
    have h := congrArg (fun Q : MvPolynomial (Fin d) ℝ => Q.coeff c) hdtrace
    rw [normalTracePolynomial_coeff, if_pos hc0, MvPolynomial.coeff_zero,
      MvPolynomial.coeff_pderiv, hca, hc0] at h
    simpa using h

/-- The full second-partial coefficient formula, including the exact
two nonzero normal factors needed in the continuation recurrence. -/
theorem coeff_second_pderiv (P : MvPolynomial (Fin d) ℝ)
    (i : Fin d) (a : Fin d →₀ ℕ) :
    (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)).coeff a =
      P.coeff (a + Finsupp.single i 2) * ((a i : ℝ) + 2) * ((a i : ℝ) + 1) := by
  classical
  have he : a + Finsupp.single i 1 + Finsupp.single i 1 =
      a + Finsupp.single i 2 := by
    ext j
    by_cases hji : j = i
    · subst j
      simp <;> omega
    · simp [hji, Ne.symm hji]
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, he]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one]
  ring

/-- The recurrence is derived from the formal Laplace equation, not
supplied as a certificate.  Induction on the normal exponent gives every
coefficient, including all high-order and interior modes. -/
theorem formal_harmonic_zero_of_first_two_layers
    (i : Fin d) (P : MvPolynomial (Fin d) ℝ)
    (hLap : formalLaplacian P = 0)
    (hinit : ∀ a : Fin d →₀ ℕ, a i ≤ 1 → P.coeff a = 0) : P = 0 := by
  classical
  have hall : ∀ n : ℕ, ∀ a : Fin d →₀ ℕ, a i = n → P.coeff a = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a han
      by_cases hn : n ≤ 1
      · exact hinit a (by omega)
      · have hn2 : 2 ≤ n := by omega
        let c : Fin d →₀ ℕ := a - Finsupp.single i 2
        have hci : c i = n - 2 := by simp [c, han]
        have hca : c + Finsupp.single i 2 = a := by
          ext j
          by_cases hji : j = i
          · subst j
            simp [c, han] <;> omega
          · simp [c, hji, Ne.symm hji]
        have hother (j : Fin d) (hji : j ≠ i) :
            (MvPolynomial.pderiv j (MvPolynomial.pderiv j P)).coeff c = 0 := by
          rw [coeff_second_pderiv]
          have hcj : (c + Finsupp.single j 2 : Fin d →₀ ℕ) i = n - 2 := by
            simp [hci, hji, Ne.symm hji]
          rw [ih (n - 2) (by omega) _ hcj]
          ring
        have hsum := congrArg (fun Q : MvPolynomial (Fin d) ℝ => Q.coeff c) hLap
        change (formalLaplacian P).coeff c = 0 at hsum
        rw [formalLaplacian, MvPolynomial.coeff_sum,
          Finset.sum_eq_single i (fun j hj hji => hother j hji) (by simp),
          coeff_second_pderiv, hca] at hsum
        have hfac1 : (c i : ℝ) + 2 ≠ 0 := by positivity
        have hfac2 : (c i : ℝ) + 1 ≠ 0 := by positivity
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hfac2)).resolve_right hfac1
  apply MvPolynomial.ext
  intro a
  simpa using hall (a i) a rfl

/-- Complete hyperplane Cauchy uniqueness for an actual harmonic
polynomial function.  No facet-node substitution occurs. -/
theorem formal_harmonic_cauchy_unique
    (i : Fin d) (P : MvPolynomial (Fin d) ℝ)
    (hLap : polynomialLaplacian (formalPolynomialFunction P) = 0)
    (hvalue : ∀ x : E d, x i = 0 → formalPolynomialFunction P x = 0)
    (hnormal : ∀ x : E d, x i = 0 →
      directional (EuclideanSpace.basisFun (Fin d) ℝ i) (formalPolynomialFunction P) x = 0) :
    P = 0 :=
  formal_harmonic_zero_of_first_two_layers i P
    (formalLaplacian_eq_zero_of_evaluation P hLap)
    (first_two_normal_layers_zero i P hvalue hnormal)

/-- The semantic total-degree space is connected to the recurrence by
the actual coefficient representation, with no separate assumed chart
polynomial or continuation equivalence. -/
theorem polynomial_harmonic_cauchy_unique
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k) (i : Fin d)
    (hLap : polynomialLaplacian p = 0)
    (hvalue : ∀ x : E d, x i = 0 → p x = 0)
    (hnormal : ∀ x : E d, x i = 0 →
      directional (EuclideanSpace.basisFun (Fin d) ℝ i) p x = 0) : p = 0 := by
  obtain ⟨c, rfl⟩ := (mem_totalDegreeSpace_iff p).mp hp
  have he : formalPolynomialFunction (coefficientPolynomial c) = evalPolynomial c := by
    funext x
    exact coefficientPolynomial_eval c x
  have hz := formal_harmonic_cauchy_unique i (coefficientPolynomial c)
    (by simpa only [he] using hLap) (by simpa only [he] using hvalue)
    (by simpa only [he] using hnormal)
  rw [← he, hz]
  funext x
  simp [formalPolynomialFunction]

/-- Actual linear projection which deletes one physical coordinate. -/
def coordinateEraseLinear (i : Fin d) : E d →ₗ[ℝ] E d where
  toFun x := x - (x i) • EuclideanSpace.basisFun (Fin d) ℝ i
  map_add' x y := by
    simp only [PiLp.add_apply, add_smul]
    abel
  map_smul' r x := by
    simp only [PiLp.smul_apply, smul_eq_mul, smul_sub, smul_smul, RingHom.id_apply]

@[simp] theorem coordinateEraseLinear_coordinate (i : Fin d) (x : E d) :
    coordinateEraseLinear i x i = 0 := by
  simp [coordinateEraseLinear, EuclideanSpace.basisFun_apply]

theorem coordinateEraseLinear_fix (i : Fin d) (x : E d) (hx : x i = 0) :
    coordinateEraseLinear i x = x := by
  simp [coordinateEraseLinear, hx]

/-- A relative-open piece of the complete hyperplane determines its
polynomial trace.  The ambient open cylinder used in the identity theorem
is produced as the preimage under the actual coordinate projection. -/
theorem polynomial_hyperplane_identity
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k) (i : Fin d)
    {U : Set (E d)} (hU : IsOpen U) (hne : ∃ x ∈ U, x i = 0)
    (hz : ∀ x ∈ U, x i = 0 → p x = 0) :
    ∀ x : E d, x i = 0 → p x = 0 := by
  let A : E d →ᵃ[ℝ] E d := (coordinateEraseLinear i).toAffineMap
  have hpre : IsOpen (A ⁻¹' U) :=
    hU.preimage (coordinateEraseLinear i).toContinuousLinearMap.continuous
  have hpreNe : (A ⁻¹' U).Nonempty := by
    obtain ⟨x, hxU, hxi⟩ := hne
    refine ⟨x, ?_⟩
    change coordinateEraseLinear i x ∈ U
    rw [coordinateEraseLinear_fix i x hxi]
    exact hxU
  have hpA : (fun x => p (A x)) = 0 := by
    apply totalDegree_eq_zero_of_eqOn_open (totalDegree_comp_affine hp A) hpre hpreNe
    intro x hx
    exact hz (A x) hx (coordinateEraseLinear_coordinate i x)
  intro x hx
  have hh := congrFun hpA x
  change p (coordinateEraseLinear i x) = 0 at hh
  rw [coordinateEraseLinear_fix i x hx] at hh
  exact hh

theorem polynomial_harmonic_cauchy_unique_on_open_plane
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k) (i : Fin d)
    (hLap : polynomialLaplacian p = 0)
    {U : Set (E d)} (hU : IsOpen U) (hne : ∃ x ∈ U, x i = 0)
    (hvalue : ∀ x ∈ U, x i = 0 → p x = 0)
    (hnormal : ∀ x ∈ U, x i = 0 →
      directional (EuclideanSpace.basisFun (Fin d) ℝ i) p x = 0) : p = 0 :=
  polynomial_harmonic_cauchy_unique hp i hLap
    (polynomial_hyperplane_identity hp i hU hne hvalue)
    (polynomial_hyperplane_identity
      (directional_totalDegree_mem (EuclideanSpace.basisFun (Fin d) ℝ i) hp)
      i hU hne hnormal)

/-- A genuine affine isometry, allowed to reverse orientation. -/
def rigidAffineChart (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) : E d →ᵃ[ℝ] E d :=
  AffineMap.const ℝ _ c + e.toLinearEquiv.toLinearMap.toAffineMap

@[simp] theorem rigidAffineChart_apply (e : E d ≃ₗᵢ[ℝ] E d)
    (c x : E d) : rigidAffineChart e c x = c + e x := rfl

theorem directional_comp_rigidAffineChart
    (e : E d ≃ₗᵢ[ℝ] E d) (c v : E d) {p : E d → ℝ}
    (hp : Differentiable ℝ p) :
    directional v (fun x => p (rigidAffineChart e c x)) =
      fun x => directional (e v) p (rigidAffineChart e c x) := by
  funext x
  have hA : HasFDerivAt (rigidAffineChart e c : E d → E d)
      (e : E d →L[ℝ] E d) x := (e : E d →L[ℝ] E d).hasFDerivAt.const_add c
  change fderiv ℝ (p ∘ rigidAffineChart e c) x v = _
  rw [((hp _).hasFDerivAt.comp x hA).fderiv]
  rfl

/-- Physical harmonicity is transported through the actual rigid chart,
using the second-derivative chain rule and the proved basis-independence
of the zero-Laplacian condition. -/
theorem polynomialLaplacian_comp_rigidAffineChart_eq_zero
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k)
    (hLap : polynomialLaplacian p = 0) :
    polynomialLaplacian (fun x => p (rigidAffineChart e c x)) = 0 := by
  let b : OrthonormalBasis (Fin d) ℝ (E d) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).map e
  have hb : basisLaplacian b p = 0 :=
    basisLaplacian_eq_zero_of_polynomialLaplacian_eq_zero b hp hLap
  funext x
  change (∑ i, directional (EuclideanSpace.basisFun (Fin d) ℝ i)
    (directional (EuclideanSpace.basisFun (Fin d) ℝ i)
      (fun y => p (rigidAffineChart e c y)))) x = 0
  simp_rw [directional_comp_rigidAffineChart e c _
    ((totalDegree_contDiff hp).differentiable (by simp))]
  have hD (i : Fin d) :
      directional (EuclideanSpace.basisFun (Fin d) ℝ i)
        (fun y => directional (e (EuclideanSpace.basisFun (Fin d) ℝ i)) p
          (rigidAffineChart e c y)) =
      fun y => directional (e (EuclideanSpace.basisFun (Fin d) ℝ i))
        (directional (e (EuclideanSpace.basisFun (Fin d) ℝ i)) p)
          (rigidAffineChart e c y) :=
    directional_comp_rigidAffineChart e c _
      ((totalDegree_contDiff (directional_totalDegree_mem _ hp)).differentiable (by simp))
  simp_rw [hD]
  have hh := congrFun hb (rigidAffineChart e c x)
  simpa [basisLaplacian, b, OrthonormalBasis.map_apply] using hh

/-- Cauchy continuation from a genuine relative-open facet portion in
an arbitrary orthonormal normal chart.  Normal derivatives use one common
physical orientation `e(e_i)` on both sides. -/
theorem polynomial_harmonic_cauchy_unique_in_rigid_chart
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) (i : Fin d)
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k)
    (hLap : polynomialLaplacian p = 0)
    {U : Set (E d)} (hU : IsOpen U) (hne : ∃ x ∈ U, x i = 0)
    (hvalue : ∀ x ∈ U, x i = 0 → p (rigidAffineChart e c x) = 0)
    (hnormal : ∀ x ∈ U, x i = 0 →
      directional (e (EuclideanSpace.basisFun (Fin d) ℝ i)) p (rigidAffineChart e c x) = 0) :
    p = 0 := by
  have hq : (fun x => p (rigidAffineChart e c x)) = 0 := by
    apply polynomial_harmonic_cauchy_unique_on_open_plane
      (totalDegree_comp_affine hp (rigidAffineChart e c)) i
      (polynomialLaplacian_comp_rigidAffineChart_eq_zero e c hp hLap) hU hne hvalue
    rw [directional_comp_rigidAffineChart e c _
      ((totalDegree_contDiff hp).differentiable (by simp))]
    exact hnormal
  funext y
  have hh := congrFun hq (e.symm (y - c))
  have hy : rigidAffineChart e c (e.symm (y - c)) = y := by
    simp only [rigidAffineChart_apply, e.apply_symm_apply]
    abel
  simpa only [hy, Pi.zero_apply] using hh

/-- Two harmonic cell polynomials with the same complete value and
normal traces on a relative-open facet piece are identical everywhere.
The normal has the same orientation in both derivative expressions. -/
theorem harmonic_polynomials_eq_of_cauchy_in_rigid_chart
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) (i : Fin d)
    {l : ℕ} {p q : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) (hq : q ∈ totalDegreeSpace d l)
    (hLapP : polynomialLaplacian p = 0) (hLapQ : polynomialLaplacian q = 0)
    {U : Set (E d)} (hU : IsOpen U) (hne : ∃ x ∈ U, x i = 0)
    (hvalue : ∀ x ∈ U, x i = 0 →
      p (rigidAffineChart e c x) = q (rigidAffineChart e c x))
    (hnormal : ∀ x ∈ U, x i = 0 →
      directional (e (EuclideanSpace.basisFun (Fin d) ℝ i)) p (rigidAffineChart e c x) =
      directional (e (EuclideanSpace.basisFun (Fin d) ℝ i)) q (rigidAffineChart e c x)) :
    p = q := by
  apply sub_eq_zero.mp
  have hpq : p - q ∈ totalDegreeSpace d (max k l) :=
    (totalDegreeSpace d (max k l)).sub_mem
      (totalDegreeSpace_mono (le_max_left k l) hp)
      (totalDegreeSpace_mono (le_max_right k l) hq)
  apply polynomial_harmonic_cauchy_unique_in_rigid_chart e c i hpq
    (by rw [polynomialLaplacian_sub hp hq, hLapP, hLapQ, sub_self]) hU hne
  · intro x hx hxi
    exact sub_eq_zero.mpr (hvalue x hx hxi)
  · rw [directional_sub _
      ((totalDegree_contDiff hp).differentiable (by simp))
      ((totalDegree_contDiff hq).differentiable (by simp))]
    intro x hx hxi
    exact sub_eq_zero.mpr (hnormal x hx hxi)

end RitzPk
