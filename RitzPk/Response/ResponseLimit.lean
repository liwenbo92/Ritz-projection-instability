import RitzPk.Response.StationaryFrame

noncomputable section
set_option autoImplicit false
namespace RitzPk
open Filter
open scoped Topology BigOperators
variable {X H ι : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [Fintype ι]

/-- The bilinear limit of quadratic values by polarization. -/
def actionLimitDiagonal (A : ℕ → RealAction X) (x : X) : ℝ := ⨆ n, A n x x

def actionLimitPair (A : ℕ → RealAction X) (x y : X) : ℝ :=
  (actionLimitDiagonal A (x+y) - actionLimitDiagonal A (x-y))/4

theorem action_polarization (a : RealAction X) (hs : actionSymmetric a) (x y : X) :
    a x y = (a (x+y) (x+y) - a (x-y) (x-y))/4 := by
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply,hs y x]
  ring

theorem actionLimitPair_tendsto (A : ℕ → RealAction X) (hs : ∀ n, actionSymmetric (A n))
    (hlim : ∀ x, Tendsto (fun n => A n x x) atTop (𝓝 (actionLimitDiagonal A x))) (x y : X) :
    Tendsto (fun n => A n x y) atTop (𝓝 (actionLimitPair A x y)) := by
  have h := ((hlim (x+y)).sub (hlim (x-y))).div_const 4
  unfold actionLimitPair
  convert h using 1
  funext n
  exact action_polarization _ (hs n) x y

/-- Construct the bilinear form itself, using uniqueness of scalar limits
for each of the two linearity laws. No matrix coefficient is dropped. -/
def actionLimit (A : ℕ → RealAction X) (hs : ∀ n, actionSymmetric (A n))
    (hlim : ∀ x, Tendsto (fun n => A n x x) atTop (𝓝 (actionLimitDiagonal A x))) : RealAction X where
  toFun x := {
    toFun := actionLimitPair A x
    map_add' y z := by
      apply tendsto_nhds_unique (actionLimitPair_tendsto A hs hlim x (y+z))
      simpa only [map_add] using (actionLimitPair_tendsto A hs hlim x y).add
        (actionLimitPair_tendsto A hs hlim x z)
    map_smul' r y := by
      apply tendsto_nhds_unique (actionLimitPair_tendsto A hs hlim x (r • y))
      simpa only [map_smul,smul_eq_mul,RingHom.id_apply] using
        (actionLimitPair_tendsto A hs hlim x y).const_mul r }
  map_add' x y := by
    ext z
    apply tendsto_nhds_unique (actionLimitPair_tendsto A hs hlim (x+y) z)
    simpa only [map_add,LinearMap.add_apply] using! (actionLimitPair_tendsto A hs hlim x z).add
      (actionLimitPair_tendsto A hs hlim y z)
  map_smul' r x := by
    ext y
    apply tendsto_nhds_unique (actionLimitPair_tendsto A hs hlim (r • x) y)
    simpa only [map_smul,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply] using!
      (actionLimitPair_tendsto A hs hlim x y).const_mul r

theorem actionLimit_diag (A : ℕ → RealAction X) (hs : ∀ n, actionSymmetric (A n))
    (hlim : ∀ x, Tendsto (fun n => A n x x) atTop (𝓝 (actionLimitDiagonal A x))) (x : X) :
    actionLimit A hs hlim x x = actionLimitDiagonal A x :=
  tendsto_nhds_unique (actionLimitPair_tendsto A hs hlim x x) (hlim x)

theorem actionLimit_symm (A : ℕ → RealAction X) (hs : ∀ n, actionSymmetric (A n))
    (hlim : ∀ x, Tendsto (fun n => A n x x) atTop (𝓝 (actionLimitDiagonal A x))) :
    actionSymmetric (actionLimit A hs hlim) := by
  intro x y
  apply tendsto_nhds_unique (actionLimitPair_tendsto A hs hlim x y)
  simpa only [hs _ x y] using! actionLimitPair_tendsto A hs hlim y x

namespace ResponseFrame
variable (F : ResponseFrame H X ι)

def iterateForms (n : ℕ) : RealAction X := (F.iterate n).val

theorem iterateForms_mono (x : X) : Monotone (fun n => F.iterateForms n x x) :=
  monotone_nat_of_le_succ (fun n => F.iterate_step n x)

theorem iterateForms_upper (n : ℕ) (x : X) : F.iterateForms n x x ≤ F.upper x x := by
  cases n with
  | zero =>
    have h := actionPositive_psd F.bare F.barePos (F.zeroChild x)
    simpa [iterateForms,iterate,upper] using h
  | succ n => exact (F.iterate_bounds n).2 x

theorem iterateForms_tendsto (x : X) :
    Tendsto (fun n => F.iterateForms n x x) atTop (𝓝 (actionLimitDiagonal F.iterateForms x)) := by
  have hbd : BddAbove (Set.range fun n => F.iterateForms n x x) :=
    ⟨F.upper x x, by rintro _ ⟨n,rfl⟩; exact F.iterateForms_upper n x⟩
  -- Standard monotone bounded real sequence convergence (Mathlib).
  exact tendsto_atTop_ciSup (F.iterateForms_mono x) hbd

def limitForm : RealAction X := actionLimit F.iterateForms F.iterate_symm F.iterateForms_tendsto

theorem limitForm_symm : actionSymmetric F.limitForm := actionLimit_symm _ _ _

theorem iterate_le_limit (n : ℕ) : actionLE (F.iterateForms n) F.limitForm := by
  intro x
  rw [limitForm,actionLimit_diag]
  refine le_ciSup (f := fun m => F.iterateForms m x x) ?_ n
  exact ⟨F.upper x x, by rintro _ ⟨n,rfl⟩; exact F.iterateForms_upper n x⟩

theorem lower_le_limit : actionLE F.lower F.limitForm := by
  intro x
  exact F.iterate_le_limit 1 x

theorem limitForm_positive : actionPositive F.limitForm := fun x hx =>
  (F.response_positive 0 zeroPSD x hx).trans_le (F.lower_le_limit x)

def RelativeLimitGate : Prop := ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
  actionLE F.limitForm ((1+ε) • F.iterateForms n)

/-- The upper competitor bound also gives multiplicative stability of
response, without inverting any singular terminal matrix. -/
theorem response_scale_upper (A : RealAction X) (hAs : actionSymmetric A) (hA : actionPSD A)
    (b : ℝ) (hb : 1 ≤ b) (x : X) :
    F.response (b • A) (actionPSD_smul A hA b (by linarith)) x x ≤ b*F.response A hA x x := by
  let u := F.lift A hA x
  have hm := (F.lift_minimizes (b • A) (actionSymmetric_smul A hAs b)
    (actionPSD_smul A hA b (by linarith)) x).2 u (F.lift_trace A hA x)
  have hb0 := actionPositive_psd F.bare F.barePos u
  change F.response _ _ x x ≤ _ at hm
  change _ ≤ b*F.loaded A u u
  apply hm.trans
  simp only [F.loaded_apply,LinearMap.smul_apply,smul_eq_mul,mul_add,Finset.mul_sum]
  have hsum : (∑ i, F.weight i * (b * A (F.child i u) (F.child i u))) =
      ∑ i, b * (F.weight i * A (F.child i u) (F.child i u)) := by
    apply Finset.sum_congr rfl; intro i hi; ring
  rw [hsum]
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) hb0]

/-- All remaining fixed-point reasoning follows from the finite-dimensional
relative convergence lemma, not from a hypothetical preexisting minimizer.
Proof by two inequalities and polarization. -/
theorem limit_is_fixed (hrel : F.RelativeLimitGate) :
    F.response F.limitForm (actionPositive_psd _ F.limitForm_positive) = F.limitForm := by
  let hp := actionPositive_psd F.limitForm F.limitForm_positive
  let A := F.response F.limitForm hp
  have hlow (x : X) : F.limitForm x x ≤ A x x := by
    rw [limitForm,actionLimit_diag,actionLimitDiagonal]
    apply ciSup_le
    intro n
    cases n with
    | zero => simpa [iterateForms,iterate] using F.response_psd F.limitForm hp x
    | succ n =>
      exact F.response_mono (F.iterate_symm n) F.limitForm_symm _ hp (F.iterate_le_limit n) x
  have hhigh (x : X) : A x x ≤ F.limitForm x x := by
    by_contra hn
    have hgap : 0 < A x x - F.limitForm x x := by linarith
    let ε := (A x x - F.limitForm x x)/(2*(F.limitForm x x+1))
    have he : 0 < ε := div_pos hgap (by linarith [hp x])
    obtain ⟨n,hn⟩ := hrel ε he
    have hbn : 1 ≤ 1+ε := by linarith
    have hm := F.response_mono F.limitForm_symm
      (actionSymmetric_smul _ (F.iterate_symm n) _) hp
      (actionPSD_smul _ (F.iterate n).property _ (by linarith)) hn x
    have hscale := F.response_scale_upper (F.iterateForms n) (F.iterate_symm n)
      (F.iterate n).property (1+ε) hbn x
    have hnext := F.iterate_le_limit (n+1) x
    change F.response (F.iterateForms n) (F.iterate n).property x x ≤ _ at hnext
    have hb := (hm.trans hscale).trans (mul_le_mul_of_nonneg_left hnext (by linarith))
    change A x x ≤ _ at hb
    have hε : ε*(2*(F.limitForm x x+1)) = A x x - F.limitForm x x := by
      exact div_mul_cancel₀ _ (ne_of_gt (show 0 < 2*(F.limitForm x x+1) by linarith [hp x]))
    nlinarith [mul_pos he (show 0 < F.limitForm x x+2 by linarith [hp x])]
  ext x y
  rw [action_polarization A (F.response_symm _ F.limitForm_symm hp),
      action_polarization F.limitForm F.limitForm_symm]
  rw [le_antisymm (hhigh (x+y)) (hlow (x+y)),le_antisymm (hhigh (x-y)) (hlow (x-y))]

def fixedOfRelativeLimit (h : F.RelativeLimitGate) : F.FixedResponse where
  S := F.limitForm
  symm := F.limitForm_symm
  psd := actionPositive_psd _ F.limitForm_positive
  fixed := F.limit_is_fixed h
end ResponseFrame
end RitzPk
