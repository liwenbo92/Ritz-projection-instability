import RitzPk.Completion.Core.RelativeBilinearBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.FinitePerturbedResponse
open scoped BigOperators

variable {H X I : Type*} [AddCommGroup H] [Module ℝ H]
  [FiniteDimensional ℝ H] [AddCommGroup X] [Module ℝ X] [Fintype I]

/-- The lower scalar recurrence is valid on every complete legal root
fibre, hence in particular at the actual perturbed minimizer. -/
theorem lower_on_fibre (F : ResponseFrame H X I) (S : F.FixedResponse)
    (theta c r a : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hside : r*a ≤ c)
    (hfloor : ∀ x, (1-theta)*S.S x x ≤ F.lower x x)
    (B P : RealAction H) (rho : I → ℝ) (A : I → RealAction X)
    (hP : ∀ u, P u u = B u u + ∑ i, F.weight i*rho i*A i (F.child i u) (F.child i u))
    (hB : ∀ u, c*F.bare u u ≤ B u u)
    (hrho : ∀ i, r ≤ rho i) (hrho0 : ∀ i, 0 ≤ rho i)
    (hA : ∀ i x, a*S.S x x ≤ A i x x)
    (x : X) (u : H) (hu : F.root u = x) :
    ((1-theta)*c+theta*(r*a))*S.S x x ≤ P u u := by
  let z := r*a
  have hz : 0 ≤ z := mul_nonneg hr ha
  have hcz : 0 ≤ c-z := sub_nonneg.mpr hside
  have hterm (i : I) : z*(F.weight i*S.S (F.child i u) (F.child i u)) ≤
      F.weight i*rho i*A i (F.child i u) (F.child i u) := by
    have hs : 0 ≤ a*S.S (F.child i u) (F.child i u) := mul_nonneg ha (S.psd _)
    have h₁ := mul_le_mul_of_nonneg_left (hA i (F.child i u)) (hrho0 i)
    have h₂ := mul_le_mul_of_nonneg_right (hrho i) hs
    have h₃ := mul_le_mul_of_nonneg_left (h₂.trans h₁) (F.weightNonneg i)
    dsimp [z]
    nlinarith only [h₃]
  have hobj : z*F.loaded S.S u u+(c-z)*F.bare u u ≤ P u u := by
    rw [hP, F.loaded_apply]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    rw [← Finset.mul_sum] at hsum
    nlinarith [hB u]
  have hstationary : S.S x x ≤ F.loaded S.S u u := by
    have hm := (F.lift_minimizes S.S S.symm S.psd x).2 u hu
    change F.response S.S S.psd x x ≤ _ at hm
    simpa only [S.fixed] using hm
  have hbare : (1-theta)*S.S x x ≤ F.bare u u := by
    have hm := (F.lift_minimizes 0 ResponseFrame.zeroSymm ResponseFrame.zeroPSD x).2 u hu
    have hlow : F.lower x x ≤ F.bare u u := by
      simpa [ResponseFrame.lower, ResponseFrame.response, ResponseFrame.loaded_apply] using hm
    exact (hfloor x).trans hlow
  have h₁ := mul_le_mul_of_nonneg_left hstationary hz
  have h₂ := mul_le_mul_of_nonneg_left hbare hcz
  dsimp [z] at *
  nlinarith

/-- Upper comparison at the actual stationary lift, with every child
load allowed to differ. The nonnegative side condition is essential. -/
theorem upper_at_stationary (F : ResponseFrame H X I) (S : F.FixedResponse)
    (theta c r b : ℝ) (hb : 0 ≤ b) (hside : c ≤ r*b)
    (hfloor : ∀ x, (1-theta)*S.S x x ≤ F.lower x x)
    (B P : RealAction H) (rho : I → ℝ) (A : I → RealAction X)
    (hP : ∀ u, P u u = B u u + ∑ i, F.weight i*rho i*A i (F.child i u) (F.child i u))
    (hB : ∀ u, B u u ≤ c*F.bare u u)
    (hrho : ∀ i, rho i ≤ r) (hrho0 : ∀ i, 0 ≤ rho i)
    (hA : ∀ i x, A i x x ≤ b*S.S x x) (x : X) :
    P (F.lift S.S S.psd x) (F.lift S.S S.psd x) ≤
      ((1-theta)*c+theta*(r*b))*S.S x x := by
  let u := F.lift S.S S.psd x
  let y := r*b
  have hterm (i : I) :
      F.weight i*rho i*A i (F.child i u) (F.child i u) ≤
        y*(F.weight i*S.S (F.child i u) (F.child i u)) := by
    have hs : 0 ≤ b*S.S (F.child i u) (F.child i u) := mul_nonneg hb (S.psd _)
    have h₁ := mul_le_mul_of_nonneg_left (hA i (F.child i u)) (hrho0 i)
    have h₂ := mul_le_mul_of_nonneg_right (hrho i) hs
    have h₃ := mul_le_mul_of_nonneg_left (h₁.trans h₂) (F.weightNonneg i)
    dsimp [y]
    nlinarith only [h₃]
  have hobj : P u u ≤ c*F.bare u u+
      y*(∑ i, F.weight i*S.S (F.child i u) (F.child i u)) := by
    rw [hP]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    rw [← Finset.mul_sum] at hsum
    exact add_le_add (hB u) hsum
  have he := F.fixed_energy S x
  have ht := F.fixed_child_contraction S theta hfloor x
  change S.S x x = F.bare u u+
    ∑ i, F.weight i*S.S (F.child i u) (F.child i u) at he
  change (∑ i, F.weight i*S.S (F.child i u) (F.child i u)) ≤ theta*S.S x x at ht
  have hnonneg : 0 ≤ y-c := sub_nonneg.mpr hside
  have hmul := mul_le_mul_of_nonneg_left ht hnonneg
  dsimp [u, y] at *
  linear_combination hobj + hmul - c * he

theorem weighted_scalar_error (rho s a e r : ℝ)
    (hrho0 : 0 ≤ rho) (hrho2 : rho ≤ 2) (hs : 0 ≤ s) (he : 0 ≤ e)
    (herr : |a-s| ≤ e*s) (hweight : |rho-1| ≤ r) :
    |rho*a-s| ≤ (2*e+r)*s := by
  have hidentity : rho*a-s = rho*(a-s)+(rho-1)*s := by ring
  rw [hidentity]
  calc
    _ ≤ |rho*(a-s)|+|(rho-1)*s| := abs_add_le _ _
    _ = rho*|a-s|+|rho-1| *s := by
      rw [abs_mul, abs_mul, abs_of_nonneg hrho0, abs_of_nonneg hs]
    _ ≤ rho*(e*s)+r*s := add_le_add
      (mul_le_mul_of_nonneg_left herr hrho0)
      (mul_le_mul_of_nonneg_right hweight hs)
    _ ≤ 2*(e*s)+r*s := add_le_add_left
      (mul_le_mul_of_nonneg_right hrho2 (mul_nonneg he hs)) _
    _ = _ := by ring

/-- A whole quadratic loaded-form error follows from the original
stiffness gate, independent child quadratic brackets and actual weights.
The complete fixed child maps are bounded relative to the bare action. -/
theorem loaded_quadratic_error (F : ResponseFrame H X I) (S : F.FixedResponse)
    (B P : RealAction H) (rho : I → ℝ) (A : I → RealAction X)
    (hP : ∀ u, P u u = B u u + ∑ i, F.weight i*rho i*A i (F.child i u) (F.child i u))
    (ef ea er C : ℝ) (hea : 0 ≤ ea) (her : 0 ≤ er)
    (hB : ∀ u, |B u u-F.bare u u| ≤ ef*F.bare u u)
    (hA : ∀ i x, |A i x x-S.S x x| ≤ ea*S.S x x)
    (hrho0 : ∀ i, 0 ≤ rho i) (hrho2 : ∀ i, rho i ≤ 2)
    (hrho : ∀ i, |rho i-1| ≤ er)
    (hchild : ∀ i u, S.S (F.child i u) (F.child i u) ≤ C*F.bare u u)
    (u : H) :
    |P u u-F.loaded S.S u u| ≤
      (ef+(2*ea+er)*C*(∑ i, F.weight i))*F.bare u u := by
  have hterm (i : I) :
      |F.weight i*(rho i*A i (F.child i u) (F.child i u)-
        S.S (F.child i u) (F.child i u))| ≤
      F.weight i*((2*ea+er)*C*F.bare u u) := by
    rw [abs_mul, abs_of_nonneg (F.weightNonneg i)]
    apply mul_le_mul_of_nonneg_left _ (F.weightNonneg i)
    exact (weighted_scalar_error (rho i) (S.S (F.child i u) (F.child i u))
      (A i (F.child i u) (F.child i u)) ea er (hrho0 i) (hrho2 i)
      (S.psd _) hea (hA i _) (hrho i)).trans
      (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left (hchild i u) (by positivity : 0 ≤ 2*ea+er))
  have hidentity : P u u-F.loaded S.S u u =
      (B u u-F.bare u u)+∑ i, F.weight i*
        (rho i*A i (F.child i u) (F.child i u)-S.S (F.child i u) (F.child i u)) := by
    rw [hP, F.loaded_apply]
    simp only [mul_assoc, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hidentity]
  calc
    _ ≤ |B u u-F.bare u u|+|∑ i, F.weight i*
        (rho i*A i (F.child i u) (F.child i u)-S.S (F.child i u) (F.child i u))| :=
      abs_add_le _ _
    _ ≤ ef*F.bare u u+∑ i, |F.weight i*
        (rho i*A i (F.child i u) (F.child i u)-S.S (F.child i u) (F.child i u))| :=
      add_le_add (hB u) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ef*F.bare u u+∑ i, F.weight i*((2*ea+er)*C*F.bare u u) :=
      add_le_add_right (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)) _
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Coercive absorption uses actual square roots of nonnegative energies.
It yields a quadratic field error from a linear form error. -/
theorem sqrt_energy_absorb (x y a : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a)
    (h : (1/2:ℝ)*x ≤ a*Real.sqrt y*Real.sqrt x) : x ≤ 4*a^2*y := by
  by_cases hz : x = 0
  · rw [hz]
    positivity
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hz)
    have hsxp : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxp
    have hsx := Real.sq_sqrt hx
    have ht : Real.sqrt x ≤ 2*a*Real.sqrt y := by
      apply (mul_le_mul_iff_left₀ hsxp).mp
      nlinarith only [h, hsx]
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg x) ht
    have hsq' : (Real.sqrt x)^2 ≤ (2*a*Real.sqrt y)^2 := by
      simpa only [pow_two] using hsq
    rw [Real.sq_sqrt hx, mul_pow, mul_pow, Real.sq_sqrt hy] at hsq'
    nlinarith only [hsq']

/-- Both vectors are genuine complete-fibre minimizers. Stationarity is
tested on their whole difference, retaining all root-zero field modes. -/
theorem minimizer_bare_difference (bare P R : RealAction H)
    (hbare : actionPSD bare) (hPs : actionSymmetric P) (hPp : actionPSD P)
    (hRs : actionSymmetric R) (hRp : actionPSD R)
    (root : H →ₗ[ℝ] X) (x : X) (u v : H)
    (hu : minimizesFibre P root x u) (hv : minimizesFibre R root x v)
    (a M : ℝ) (ha : 0 ≤ a) (hM : 0 ≤ M)
    (hcoercive : ∀ z, (1/2:ℝ)*bare z z ≤ P z z)
    (herror : ∀ s t, |(P-R) s t| ≤ a*Real.sqrt (bare s s)*Real.sqrt (bare t t))
    (hreference : bare v v ≤ M) :
    bare (u-v) (u-v) ≤ 4*a^2*M := by
  let z := u-v
  have hroot : root z = 0 := by dsimp [z]; rw [map_sub, hu.1, hv.1, sub_self]
  have hPstat := minimizer_stationary P hPs hPp root x u hu z hroot
  have hRstat := minimizer_stationary R hRs hRp root x v hv z hroot
  have hidentity : P z z = -((P-R) v z) := by
    change P (u-v) z = -(P v z-R v z)
    rw [map_sub P, LinearMap.sub_apply, hPstat, hRstat]
    ring
  have h₁ : (1/2:ℝ)*bare z z ≤ |(P-R) v z| := by
    calc
      _ ≤ P z z := hcoercive z
      _ = -((P-R) v z) := hidentity
      _ ≤ |(P-R) v z| := neg_le_abs _
  have h₂ : a*Real.sqrt (bare v v)*Real.sqrt (bare z z) ≤
      a*Real.sqrt M*Real.sqrt (bare z z) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hreference) ha) (Real.sqrt_nonneg _)
  exact sqrt_energy_absorb (bare z z) M a (hbare z) hM ha
    (h₁.trans ((herror v z).trans h₂))

end RitzPk.Completion.FinitePerturbedResponse
