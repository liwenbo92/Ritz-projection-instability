import RitzPk.Response.QuadraticMinimization

noncomputable section
set_option autoImplicit false
namespace RitzPk.V09Audit

/-- The minimum on the range is quadratic from attainment alone.
No linear choice of minimizing representatives is assumed. -/
theorem attained_pairing {H X : Type*} [AddCommGroup H] [Module ℝ H]
    [AddCommGroup X] [Module ℝ X] (a : RealAction H)
    (hs : actionSymmetric a) (hp : actionPSD a) (R : H →ₗ[ℝ] X)
    (att : ∀ x : LinearMap.range R, ∃ u, minimizesFibre a R x.val u) :
    ∃ A : RealAction (LinearMap.range R), actionSymmetric A ∧ actionPSD A ∧
      ∀ (x : LinearMap.range R) (u : H), minimizesFibre a R x.val u →
        (∀ v, a u v = A x (R.rangeRestrict v)) ∧ a u u = A x x ∧
        ∀ v, R v = x.val → a v v - A x x = a (v-u) (v-u) := by
  choose m hm using att
  have aux (x : LinearMap.range R) (v w : H) (h : R v = R w) :
      a (m x) v = a (m x) w := by
    have he := minimizer_stationary a hs hp R _ _ (hm x) (v-w)
      (by rw [map_sub,h,sub_self])
    exact sub_eq_zero.mp (by rwa [map_sub] at he)
  let B (x : LinearMap.range R) : LinearMap.range R →ₗ[ℝ] ℝ :=
    { toFun := fun y => a (m x) (m y)
      map_add' := fun y z => by
        rw [← map_add]
        exact aux x _ _ (by rw [(hm _).1,map_add,(hm y).1,(hm z).1]; rfl)
      map_smul' := fun t y => by
        change a (m x) (m (t • y)) = t • a (m x) (m y)
        rw [← map_smul]
        exact aux x _ _ (by rw [(hm _).1,map_smul,(hm y).1]; rfl) }
  have hB (x y) : B x y = B y x := hs _ _
  let A : RealAction (LinearMap.range R) :=
    { toFun := B
      map_add' := fun x y => by
        ext z
        rw [LinearMap.add_apply,hB (x+y),map_add,hB z x,hB z y]
      map_smul' := fun t x => by
        ext z
        change B (t • x) z = t • B x z
        rw [hB,map_smul,hB z] }
  refine ⟨A,hB,fun x => hp (m x),?_⟩
  intro x u hu
  have he (v : H) : a u v = A x (R.rangeRestrict v) := by
    have hv := minimizer_stationary a hs hp R _ _ hu (v - m (R.rangeRestrict v))
      (by rw [map_sub,(hm _).1]; exact sub_self _)
    rw [map_sub] at hv
    rw [sub_eq_zero.mp hv,hs]
    exact (aux _ _ _ (hu.1.trans (hm x).1.symm)).trans (hs _ _)
  have hu' : a u u = A x x := by rw [he,show R.rangeRestrict u = x from Subtype.ext hu.1]
  refine ⟨he,hu',?_⟩
  intro v hv
  have ho := minimizer_stationary a hs hp R _ _ hu (v-u) (by rw [map_sub,hv,hu.1,sub_self])
  rw [action_pythagoras a hs u v ho,hu',add_sub_cancel_left]

end RitzPk.V09Audit
end
