import RitzPk.Analysis.FiniteGradientSolve
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
set_option autoImplicit false

namespace RitzPk

abbrev RealAction (H : Type*) [AddCommGroup H] [Module ℝ H] := H →ₗ[ℝ] H →ₗ[ℝ] ℝ

variable {H X Y : Type*} [AddCommGroup H] [Module ℝ H]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

def actionSymmetric (a : RealAction H) : Prop := ∀ x y, a x y = a y x

def actionPSD (a : RealAction H) : Prop := ∀ x, 0 ≤ a x x

def actionPositive (a : RealAction H) : Prop := ∀ x, x ≠ 0 → 0 < a x x

def pullAction (a : RealAction H) (T : X →ₗ[ℝ] H) : RealAction X where
  toFun x := (a (T x)).comp T
  map_add' x y := by
    ext z
    simp [map_add]
  map_smul' r x := by
    ext z
    simp [map_smul, smul_eq_mul]

@[simp] theorem pullAction_apply (a : RealAction H) (T : X →ₗ[ℝ] H) (x y : X) :
    pullAction a T x y = a (T x) (T y) := rfl

theorem pullAction_symm (a : RealAction H) (h : actionSymmetric a) (T : X →ₗ[ℝ] H) :
    actionSymmetric (pullAction a T) := fun x y => h _ _

theorem pullAction_psd (a : RealAction H) (h : actionPSD a) (T : X →ₗ[ℝ] H) :
    actionPSD (pullAction a T) := fun x => h _

theorem action_expand (a : RealAction H) (hs : actionSymmetric a) (u w : H) (t : ℝ) :
    a (u + t • w) (u + t • w) = a u u + 2*t*a u w + t^2*a w w := by
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [hs w u]
  ring

theorem action_pythagoras (a : RealAction H) (hs : actionSymmetric a) (u v : H)
    (ho : a u (v-u) = 0) : a v v = a u u + a (v-u) (v-u) := by
  have h := action_expand a hs u (v-u) 1
  have he : u + (1 : ℝ) • (v-u) = v := by rw [one_smul]; abel
  rw [he,ho] at h
  simpa using h

/-- Scalar variation argument, with a positive denominator even if c=0. -/
theorem variation_linear_zero {b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ 2*t*b + t^2*c) : b = 0 := by
  by_contra hne
  have hden : 0 < c+1 := by linarith
  have hpos : 0 < (c+2)*b^2 := mul_pos (by linarith) (sq_pos_of_ne_zero hne)
  have he : 2*(-b/(c+1))*b + (-b/(c+1))^2*c = -((c+2)*b^2)/(c+1)^2 := by
    field_simp [ne_of_gt hden] <;> ring
  have hbad := h (-b/(c+1))
  rw [he] at hbad
  have hneg : -((c+2)*b^2)/(c+1)^2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hpos) (pow_pos hden 2)
  exact (not_lt_of_ge hbad) hneg

/-- The full trace fibre, with no hidden elimination of additional modes. -/
def minimizesFibre (a : RealAction H) (R : H →ₗ[ℝ] X) (x : X) (u : H) : Prop :=
  R u = x ∧ ∀ v : H, R v = x → a u u ≤ a v v

theorem minimizer_stationary (a : RealAction H) (hs : actionSymmetric a) (hp : actionPSD a)
    (R : H →ₗ[ℝ] X) (x : X) (u : H) (hm : minimizesFibre a R x u)
    (w : H) (hw : R w = 0) : a u w = 0 := by
  apply variation_linear_zero (hp w)
  intro t
  have h := hm.2 (u+t•w) (by rw [map_add,map_smul,hm.1,hw,smul_zero,add_zero])
  rw [action_expand a hs] at h
  linarith

theorem stationary_minimizes (a : RealAction H) (hs : actionSymmetric a) (hp : actionPSD a)
    (R : H →ₗ[ℝ] X) (x : X) (u : H) (hu : R u = x)
    (ho : ∀ w, R w = 0 → a u w = 0) : minimizesFibre a R x u := by
  refine ⟨hu, ?_⟩
  intro v hv
  have hz : R (v-u) = 0 := by rw [map_sub,hv,hu,sub_self]
  rw [action_pythagoras a hs u v (ho _ hz)]
  linarith [hp (v-u)]

/-- Riesz map in the algebraic dual of a positive finite-dimensional form.
This inverts a finite actual positive form, not a singular PSD form. -/
theorem positiveAction_injective (a : RealAction H) (hp : actionPositive a) : Function.Injective a := by
  intro u v h
  by_contra hne
  have hzero : a (u-v) = 0 := by rw [map_sub,h,sub_self]
  have hq : a (u-v) (u-v) = 0 := by simp [hzero]
  exact (ne_of_gt (hp (u-v) (sub_ne_zero.mpr hne))) hq

def positiveActionEquiv [FiniteDimensional ℝ H] (a : RealAction H) (hp : actionPositive a) :
    H ≃ₗ[ℝ] Module.Dual ℝ H :=
  LinearEquiv.ofInjectiveOfFinrankEq a (positiveAction_injective a hp) (by simp)

@[simp] theorem positiveActionEquiv_apply [FiniteDimensional ℝ H]
    (a : RealAction H) (hp : actionPositive a) (u : H) :
    positiveActionEquiv a hp u = a u := by
  rfl

def kernelAction (a : RealAction H) (R : H →ₗ[ℝ] X) : RealAction (LinearMap.ker R) :=
  pullAction a (LinearMap.ker R).subtype

def kernelLoad (a : RealAction H) (R : H →ₗ[ℝ] X) (s : X →ₗ[ℝ] H) :
    X →ₗ[ℝ] Module.Dual ℝ (LinearMap.ker R) where
  toFun x := (a (s x)).comp (LinearMap.ker R).subtype
  map_add' x y := by ext w; simp [map_add]
  map_smul' r x := by ext w; simp [map_smul,smul_eq_mul]

def finiteFibreLift [FiniteDimensional ℝ H] (a : RealAction H) (R : H →ₗ[ℝ] X)
    (s : X →ₗ[ℝ] H) (hk : actionPositive (kernelAction a R)) : X →ₗ[ℝ] H :=
  s - (LinearMap.ker R).subtype.comp
    ((positiveActionEquiv (kernelAction a R) hk).symm.toLinearMap.comp (kernelLoad a R s))

theorem finiteFibreLift_trace [FiniteDimensional ℝ H] (a : RealAction H) (R : H →ₗ[ℝ] X)
    (s : X →ₗ[ℝ] H) (hs : ∀ x, R (s x) = x) (hk : actionPositive (kernelAction a R)) (x : X) :
    R (finiteFibreLift a R s hk x) = x := by
  let e := positiveActionEquiv (kernelAction a R) hk
  change R (s x - ((e.symm (kernelLoad a R s x) : LinearMap.ker R) : H)) = x
  rw [map_sub,hs]
  have hz : R ((e.symm (kernelLoad a R s x) : LinearMap.ker R) : H) = 0 :=
    (e.symm (kernelLoad a R s x)).property
  rw [hz,sub_zero]

theorem finiteFibreLift_stationary [FiniteDimensional ℝ H] (a : RealAction H) (R : H →ₗ[ℝ] X)
    (s : X →ₗ[ℝ] H) (hk : actionPositive (kernelAction a R)) (x : X) (w : H) (hw : R w = 0) :
    a (finiteFibreLift a R s hk x) w = 0 := by
  let e := positiveActionEquiv (kernelAction a R) hk
  let z := e.symm (kernelLoad a R s x)
  have h : kernelAction a R z = kernelLoad a R s x := by
    simpa only [e,z,positiveActionEquiv_apply] using e.apply_symm_apply (kernelLoad a R s x)
  have hval := congrArg (fun f : Module.Dual ℝ (LinearMap.ker R) => f ⟨w,hw⟩) h
  change a (z : H) w = a (s x) w at hval
  change a (s x - (z : H)) w = 0
  simp only [map_sub,LinearMap.sub_apply,hval,sub_self]

theorem finiteFibreLift_minimizes [FiniteDimensional ℝ H] (a : RealAction H)
    (ha : actionSymmetric a) (hp : actionPSD a) (R : H →ₗ[ℝ] X)
    (s : X →ₗ[ℝ] H) (hs : ∀ x, R (s x) = x) (hk : actionPositive (kernelAction a R)) (x : X) :
    minimizesFibre a R x (finiteFibreLift a R s hk x) :=
  stationary_minimizes a ha hp R x _ (finiteFibreLift_trace a R s hs hk x)
    (fun w hw => finiteFibreLift_stationary a R s hk x w hw)

theorem finiteFibreLift_unique [FiniteDimensional ℝ H] (a : RealAction H)
    (ha : actionSymmetric a) (hp : actionPSD a) (R : H →ₗ[ℝ] X)
    (s : X →ₗ[ℝ] H) (hs : ∀ x, R (s x) = x) (hk : actionPositive (kernelAction a R))
    (x : X) (v : H) (hv : minimizesFibre a R x v) : v = finiteFibreLift a R s hk x := by
  let u := finiteFibreLift a R s hk x
  have hu := finiteFibreLift_trace a R s hs hk x
  have hz : R (v-u) = 0 := by rw [map_sub,hv.1,hu,sub_self]
  have hmin := hv.2 u hu
  rw [action_pythagoras a ha u v (finiteFibreLift_stationary a R s hk x _ hz)] at hmin
  by_contra hne
  have hpos := hk (⟨v-u,hz⟩ : LinearMap.ker R) (by
    intro he
    exact hne (sub_eq_zero.mp (congrArg Subtype.val he)))
  change 0 < a (v-u) (v-u) at hpos
  linarith

theorem response_pairing (a : RealAction H) (R : H →ₗ[ℝ] X) (L : X →ₗ[ℝ] H)
    (htrace : ∀ x, R (L x) = x) (hstat : ∀ x w, R w = 0 → a (L x) w = 0)
    (x : X) (v : H) : a (L x) v = pullAction a L x (R v) := by
  have hz : R (v-L (R v)) = 0 := by rw [map_sub,htrace,sub_self]
  have h := hstat x (v-L (R v)) hz
  simp only [map_sub,sub_eq_zero] at h
  exact h

theorem response_pythagoras (a : RealAction H) (hs : actionSymmetric a) (R : H →ₗ[ℝ] X)
    (L : X →ₗ[ℝ] H) (htrace : ∀ x, R (L x) = x)
    (hstat : ∀ x w, R w = 0 → a (L x) w = 0) (x : X) (v : H) (hv : R v = x) :
    a v v = pullAction a L x x + a (v-L x) (v-L x) := by
  exact action_pythagoras a hs (L x) v (hstat x _ (by rw [map_sub,htrace,hv,sub_self]))

/-- Monotonicity of the response under whole-form domination. Both
minimizers must be on the same complete trace fibre. -/
theorem response_mono_of_minimizers (a b : RealAction H) (R : H →ₗ[ℝ] X)
    (h : ∀ v, a v v ≤ b v v) (x : X) (u v : H)
    (hu : minimizesFibre a R x u) (hv : minimizesFibre b R x v) : a u u ≤ b v v :=
  (hu.2 v hv.1).trans (h v)

end RitzPk
