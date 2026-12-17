import RitzPk.Response.StationaryFrame

noncomputable section
set_option autoImplicit false

namespace RitzPk.ResponseFrame

variable {H X ι : Type*} [AddCommGroup H] [Module ℝ H]
  [FiniteDimensional ℝ H] [AddCommGroup X] [Module ℝ X] [Fintype ι]
  (F : ResponseFrame H X ι)

/-- Compare against any actual field with exactly the prescribed full
root trace. This is the minimization inequality of the existing lift. -/
theorem response_le_trial (A : RealAction X) (hAs : actionSymmetric A)
    (hA : actionPSD A) (x : X) (U : H) (hU : F.root U=x) :
    F.response A hA x x ≤ F.loaded A U U :=
  (F.lift_minimizes A hAs hA x).2 U hU

/-- The complete root-zero kernel is orthogonal to the actual lift. -/
theorem lift_stationary (A : RealAction X) (hA : actionPSD A)
    (x : X) (w : H) (hw : F.root w=0) :
    F.loaded A (F.lift A hA x) w=0 :=
  finiteFibreLift_stationary (F.loaded A) F.root F.zeroChild
    (F.loaded_kernel_positive A hA) x w hw

/-- Exact finite Pythagoras on the complete physical fibre. The last
term is the loaded energy of the whole field difference. -/
theorem loaded_eq_response_add_gap (A : RealAction X) (hAs : actionSymmetric A)
    (hA : actionPSD A) (x : X) (U : H) (hU : F.root U=x) :
    F.loaded A U U = F.response A hA x x+
      F.loaded A (U-F.lift A hA x) (U-F.lift A hA x) :=
  response_pythagoras (F.loaded A) (F.loaded_symm A hAs) F.root (F.lift A hA)
    (F.lift_trace A hA) (F.lift_stationary A hA) x U hU

/-- Equality with the minimum determines the actual full field, since
the original constant gauge has already been removed in ResponseFrame. -/
theorem loaded_eq_response_iff (A : RealAction X) (hAs : actionSymmetric A)
    (hA : actionPSD A) (x : X) (U : H) (hU : F.root U=x) :
    F.loaded A U U=F.response A hA x x ↔ U=F.lift A hA x := by
  constructor
  · intro he
    have hgap := F.loaded_eq_response_add_gap A hAs hA x U hU
    have hz : F.loaded A (U-F.lift A hA x) (U-F.lift A hA x)=0 := by
      linarith only [he,hgap]
    by_contra hne
    exact (ne_of_gt (F.loaded_positive A hA _ (sub_ne_zero.mpr hne))) hz
  · rintro rfl
    rfl

end RitzPk.ResponseFrame
