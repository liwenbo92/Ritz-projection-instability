import RitzPk.Completion.Planar.ReceiverFields
import RitzPk.Response.CapDecomposition

/-!
# Attained elimination of the complete physical receiver

The bare action is the actual eight-cell Dirichlet integral. The child
load acts on the full existing planar state of the actual inner trace.
Its exterior-zero Hessian is positive for every PSD child load because
the proved bare exterior-zero Hessian already is positive.

We solve on the complete exterior-trace kernel. The input is a full
matched field representative of its boundary data, so an auxiliary
choice of a section of a trace range is unnecessary. The output is
proved to depend only on all four exterior polynomials. This is a
genuine finite minimizer and exact quadratic decomposition, not an
asymptotic expansion or a uniform singular-parameter estimate.

-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def receiverLoadedAction (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) : RealAction (ReceiverFields k alpha p) :=
  matchedEnergyAction (receiverCell_compact hsg)+pullAction A (receiverInnerState hk hsg)

@[simp] theorem receiverLoadedAction_apply (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (U V : ReceiverFields k alpha p) :
    receiverLoadedAction hk hsg A U V=matchedEnergy U V+
      A (receiverInnerState hk hsg U) (receiverInnerState hk hsg V) := rfl

theorem receiverLoadedAction_symmetric (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hAs : actionSymmetric A) :
    actionSymmetric (receiverLoadedAction hk hsg A) := by
  intro U V
  simp only [receiverLoadedAction_apply,matchedEnergy_symm U V,
    hAs (receiverInnerState hk hsg U) (receiverInnerState hk hsg V)]

theorem receiverLoadedAction_nonnegative (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hA : actionPSD A) :
    actionPSD (receiverLoadedAction hk hsg A) := by
  intro U
  exact add_nonneg (matchedEnergy_self_nonneg U) (hA _)

theorem receiverLoadedAction_kernel_positive (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hA : actionPSD A) :
    kernelPositive (receiverLoadedAction hk hsg A)
      (receiverExteriorTrace k alpha p) := by
  intro U hU
  have hbare := receiverBare_kernel_positive (k := k) hsg U hU
  change 0 < matchedEnergy U.val U.val at hbare
  change 0 < matchedEnergy U.val U.val+
    A (receiverInnerState hk hsg U.val) (receiverInnerState hk hsg U.val)
  exact add_pos_of_pos_of_nonneg hbare (hA _)

abbrev ReceiverKernel (k : ℕ) (alpha : ℝ) (p : Parameters) :=
  LinearMap.ker (receiverExteriorTrace k alpha p)

def receiverKernelForcing (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) :
    ReceiverFields k alpha p →ₗ[ℝ] Module.Dual ℝ (ReceiverKernel k alpha p) where
  toFun U := (receiverLoadedAction hk hsg A U).comp (ReceiverKernel k alpha p).subtype
  map_add' U V := by ext W; simp only [map_add,LinearMap.add_apply] <;> rfl
  map_smul' c U := by ext W; simp only [map_smul,LinearMap.smul_apply] <;> rfl

private def positiveKernelEquiv {H X : Type*} [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ H] [AddCommGroup X] [Module ℝ X] (a : RealAction H)
    (R : H →ₗ[ℝ] X) (h : kernelPositive a R) :
    LinearMap.ker R ≃ₗ[ℝ] Module.Dual ℝ (LinearMap.ker R) :=
  positiveActionEquiv (kernelAction a R) h

private theorem receiver_map_sub {X : Type*} [AddCommGroup X] [Module ℝ X]
    (F : ReceiverFields k alpha p →ₗ[ℝ] X) (U V : ReceiverFields k alpha p) :
    F (U-V)=F U-F V := map_sub F U V

def receiverKernelCorrection (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hA : actionPSD A) :
    ReceiverFields k alpha p →ₗ[ℝ] ReceiverKernel k alpha p :=
  (positiveKernelEquiv (receiverLoadedAction hk hsg A) (receiverExteriorTrace k alpha p)
    (receiverLoadedAction_kernel_positive hk hsg A hA)).symm.toLinearMap.comp
      (receiverKernelForcing hk hsg A)

private def subtractCorrection {H : Type*} [AddCommGroup H] [Module ℝ H]
    (T : H →ₗ[ℝ] H) : H →ₗ[ℝ] H := LinearMap.id - T

/-- Subtract only the complete exterior-zero correction. All inner
trace, bubble and common physical offset freedoms participate in the
normal equation before the minimizer is selected. -/
def receiverFibreProjection (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hA : actionPSD A) :
    ReceiverFields k alpha p →ₗ[ℝ] ReceiverFields k alpha p :=
  subtractCorrection (H := ↥(ReceiverFields k alpha p)) ((ReceiverKernel k alpha p).subtype.comp
    (receiverKernelCorrection hk hsg A hA))

theorem receiverKernelCorrection_equation (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hA : actionPSD A)
    (U : ReceiverFields k alpha p) (W : ReceiverKernel k alpha p) :
    receiverLoadedAction hk hsg A (receiverKernelCorrection hk hsg A hA U).val W.val=
      receiverLoadedAction hk hsg A U W.val := by
  let e := positiveKernelEquiv (receiverLoadedAction hk hsg A) (receiverExteriorTrace k alpha p)
    (receiverLoadedAction_kernel_positive hk hsg A hA)
  have he : kernelAction (receiverLoadedAction hk hsg A)
      (receiverExteriorTrace k alpha p) (receiverKernelCorrection hk hsg A hA U)=
      receiverKernelForcing hk hsg A U := by
    exact e.apply_symm_apply (receiverKernelForcing hk hsg A U)
  exact congrArg (fun f : Module.Dual ℝ (ReceiverKernel k alpha p) => f W) he

theorem receiverFibreProjection_trace (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hA : actionPSD A)
    (U : ReceiverFields k alpha p) :
    receiverExteriorTrace k alpha p (receiverFibreProjection hk hsg A hA U)=
      receiverExteriorTrace k alpha p U := by
  change receiverExteriorTrace k alpha p
    (U-(receiverKernelCorrection hk hsg A hA U).val)=_
  rw [receiver_map_sub,(receiverKernelCorrection hk hsg A hA U).property,sub_zero]

theorem receiverFibreProjection_stationary (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hA : actionPSD A)
    (U W : ReceiverFields k alpha p)
    (hW : receiverExteriorTrace k alpha p W=0) :
    receiverLoadedAction hk hsg A (receiverFibreProjection hk hsg A hA U) W=0 := by
  have he := receiverKernelCorrection_equation hk hsg A hA U ⟨W,hW⟩
  change receiverLoadedAction hk hsg A
    (U-(receiverKernelCorrection hk hsg A hA U).val) W=0
  simp only [receiver_map_sub,LinearMap.sub_apply,he,sub_self]

theorem receiverFibreProjection_minimizes (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hAs : actionSymmetric A) (hA : actionPSD A)
    (U : ReceiverFields k alpha p) :
    minimizesFibre (receiverLoadedAction hk hsg A) (receiverExteriorTrace k alpha p)
      (receiverExteriorTrace k alpha p U) (receiverFibreProjection hk hsg A hA U) :=
  stationary_minimizes _ (receiverLoadedAction_symmetric hk hsg A hAs)
    (receiverLoadedAction_nonnegative hk hsg A hA) _ _ _
    (receiverFibreProjection_trace hk hsg A hA U)
    (receiverFibreProjection_stationary hk hsg A hA U)

theorem receiverFibreProjection_unique (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hAs : actionSymmetric A) (hA : actionPSD A)
    (U V : ReceiverFields k alpha p)
    (hV : minimizesFibre (receiverLoadedAction hk hsg A) (receiverExteriorTrace k alpha p)
      (receiverExteriorTrace k alpha p U) V) :
    V=receiverFibreProjection hk hsg A hA U := by
  let L := receiverFibreProjection hk hsg A hA U
  have hL : receiverExteriorTrace k alpha p L=receiverExteriorTrace k alpha p U :=
    receiverFibreProjection_trace hk hsg A hA U
  have hz : receiverExteriorTrace k alpha p (V-L)=0 := by
    rw [receiver_map_sub,hV.1,hL,sub_self]
  have hmin := hV.2 L hL
  rw [action_pythagoras _ (receiverLoadedAction_symmetric hk hsg A hAs) L V
    (receiverFibreProjection_stationary hk hsg A hA U _ hz)] at hmin
  by_contra hne
  have hpos := receiverLoadedAction_kernel_positive hk hsg A hA
    (⟨V-L,hz⟩ : ReceiverKernel k alpha p) (by
      intro he
      exact hne (sub_eq_zero.mp (congrArg Subtype.val he)))
  change 0 < receiverLoadedAction hk hsg A (V-L) (V-L) at hpos
  linarith

/-- The minimizer is intrinsic to the complete four-edge exterior
trace, independent of its matched-field representative. -/
theorem receiverFibreProjection_trace_congr (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hAs : actionSymmetric A) (hA : actionPSD A)
    (U V : ReceiverFields k alpha p)
    (hUV : receiverExteriorTrace k alpha p U=receiverExteriorTrace k alpha p V) :
    receiverFibreProjection hk hsg A hA U=receiverFibreProjection hk hsg A hA V := by
  apply receiverFibreProjection_unique hk hsg A hAs hA V
  rw [← hUV]
  exact receiverFibreProjection_minimizes hk hsg A hAs hA U

theorem receiverFibreProjection_idempotent (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hAs : actionSymmetric A) (hA : actionPSD A)
    (U : ReceiverFields k alpha p) :
    receiverFibreProjection hk hsg A hA (receiverFibreProjection hk hsg A hA U)=
      receiverFibreProjection hk hsg A hA U :=
  receiverFibreProjection_trace_congr hk hsg A hAs hA _ U
    (receiverFibreProjection_trace hk hsg A hA U)

def receiverCondensedAction (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hA : actionPSD A) :
    RealAction (ReceiverFields k alpha p) :=
  pullAction (receiverLoadedAction hk hsg A) (receiverFibreProjection hk hsg A hA)

theorem receiverCondensedAction_pairing (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hA : actionPSD A)
    (U V : ReceiverFields k alpha p) :
    receiverLoadedAction hk hsg A (receiverFibreProjection hk hsg A hA U) V=
      receiverCondensedAction hk hsg A hA U V := by
  have hz : receiverExteriorTrace k alpha p
      (V-receiverFibreProjection hk hsg A hA V)=0 := by
    rw [receiver_map_sub,receiverFibreProjection_trace,sub_self]
  have h := receiverFibreProjection_stationary hk hsg A hA U _ hz
  rw [receiver_map_sub] at h
  change receiverLoadedAction hk hsg A (receiverFibreProjection hk hsg A hA U) V-
    receiverCondensedAction hk hsg A hA U V=0 at h
  exact sub_eq_zero.mp h

theorem receiverCondensedAction_pythagoras (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon)
    (A : RealAction (PlanarState k alpha)) (hAs : actionSymmetric A) (hA : actionPSD A)
    (U V : ReceiverFields k alpha p)
    (hUV : receiverExteriorTrace k alpha p V=receiverExteriorTrace k alpha p U) :
    receiverLoadedAction hk hsg A V V=receiverCondensedAction hk hsg A hA U U+
      receiverLoadedAction hk hsg A
        (V-receiverFibreProjection hk hsg A hA U)
        (V-receiverFibreProjection hk hsg A hA U) := by
  have hz : receiverExteriorTrace k alpha p
      (V-receiverFibreProjection hk hsg A hA U)=0 := by
    rw [receiver_map_sub,receiverFibreProjection_trace,hUV,sub_self]
  exact action_pythagoras _ (receiverLoadedAction_symmetric hk hsg A hAs)
    (receiverFibreProjection hk hsg A hA U) V
    (receiverFibreProjection_stationary hk hsg A hA U _ hz)

end RitzPk.Completion.Planar
