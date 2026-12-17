import RitzPk.Completion.Public.BandRows
import RitzPk.Completion.Public.BandStageInput
import RitzPk.Completion.Public.BandGrading
import RitzPk.Completion.Public.SuppliedSchedules
import RitzPk.Completion.Inputs.FixedInputAsymptotics
import RitzPk.Completion.Core.AllDegree

/-!
# I06: one physical input after an entire prescribed countable catalogue

Each entry has its own bounded ambient set, geometry degree, prescribed
dyadic backgrounds and structural constants.  All entries approximate
the same original open set.  The collection and epsilon precede U;
the later family label, solution degree and grading do not determine U.
The legal stage datum below is the same physical H01 class after zero
extension.  It is not an arbitrary geometric transport of that input.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric
open RitzPk.Completion.Inputs
open scoped Topology Distributions ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Concrete P27 premises for one prescribed entry.  The normalized
control and scaled forward powers concern every cell; they cannot be
replaced by control of one subsequently chosen host.  The q=1 higher-
forward range is empty, but the existing second-order density gate is
retained by ControlledPolynomialSupply. -/
structure P27FamilyEntry (Ω : TopologicalSpace.Opens (E d)) where
  ambient : TopologicalSpace.Opens (E d)
  geometryDegree : ℕ
  geometryDegree_pos : 1 ≤ geometryDegree
  family : SuppliedMappedFamily ambient
  control : ControlledPolynomialSupply Ω family geometryDegree
  ell : ℝ
  ell_pos : 0 < ell
  dyadic : DyadicSupply family ell
  subpower : family.Subpower

/-- One multiplier for all finitely many required forward orders and
one final normalized-map bound, chosen before the grading request. -/
structure P27CompletionConstants where
  derivativeFactor : ℝ
  derivativeFactor_ge_one : 1 ≤ derivativeFactor
  normalized : ℝ
  normalized_pos : 0 < normalized

def P27OriginalApproximation (E : P27FamilyEntry Ω)
    {k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d E.ambient} {Λ ν : ℝ}
    (F : StrongFamily E.ambient k hd .nonnegative C E.ell Λ ν) : Prop :=
  ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
    ∃ v : (F.stage J).ambientSpace E.ambient (F.inner J),
      ‖H01_inclusion E.control.originalInside u-(v : H01 E.ambient)‖ < ε

structure PrescribedEntryExtras (E : P27FamilyEntry Ω) {ε : ℝ}
    (U : CommonInput Ω ε) (G : P27CompletionConstants)
    (k : ℕ) (hd : 2 ≤ d) (C : StructuralConstants d E.ambient) (Λ ν : ℝ)
    (F : StrongFamily E.ambient k hd .nonnegative C E.ell Λ ν) where
  (offset slope : ℕ)
  slope_pos : 1 ≤ slope
  replace : ∀ J, OneHostReplacement
    (E.family.mesh (linearLevel offset slope J))
  stage_eq : ∀ J, F.stage J = .mapped
    (E.family.domain (linearLevel offset slope J)) (replace J).mesh
  normalized : ∀ J, (replace J).mesh.MetricBounds G.normalized
  secondDerivative : ∀ J i x, x ∈ ((replace J).mesh.T i).refCell →
    ‖iteratedFDeriv ℝ 2 ((replace J).mesh.T i).forward x‖ ≤
      G.derivativeFactor*E.control.secondConstant*
        (Metric.diam ((replace J).mesh.T i).cell)^2
  higherForward : ∀ j : ℕ, 2 ≤ j → j ≤ E.geometryDegree → ∀ J i x,
    x ∈ ((replace J).mesh.T i).refCell →
      ‖iteratedFDeriv ℝ j ((replace J).mesh.T i).forward x‖ ≤
        G.derivativeFactor*E.control.forwardConstant j*
          (Metric.diam ((replace J).mesh.T i).cell)^j
  approximation : P27OriginalApproximation E F
  stageInput : ∀ J, H01 (F.stage J).trial.D
  physicalInput : ∀ J, H01_inclusion (F.inner J) (stageInput J) =
    H01_inclusion E.control.originalInside U.u

namespace PrescribedEntryExtras
variable {E : P27FamilyEntry Ω} {ε : ℝ} {U : CommonInput Ω ε}
  {G : P27CompletionConstants} {k : ℕ} {hd : 2 ≤ d}
  {C : StructuralConstants d E.ambient} {Λ ν : ℝ}
  {F : StrongFamily E.ambient k hd .nonnegative C E.ell Λ ν}
  (X : PrescribedEntryExtras E U G k hd C Λ ν F)

theorem polynomial_geometry (J : ℕ) :
    (X.replace J).mesh.PolynomialGeometryOn E.geometryDegree :=
  (X.replace J).preserves_polynomial_geometry E.geometryDegree
    (E.control.polynomial (linearLevel X.offset X.slope J))

/-- The representative on the computed domain is literally U's chosen
physical representative, including its zero values off that domain. -/
theorem stage_value (J : ℕ) :
    H01_value (F.stage J).trial.D (X.stageInput J) =ᵐ[volume] U.value := by
  have h := congrArg (H01_value E.ambient) (X.physicalInput J)
  simp only [H01_inclusion_value] at h
  rw [h]
  exact U.representation

theorem stage_gradient (J : ℕ) :
    H01_gradient (F.stage J).trial.D (X.stageInput J) = H01_gradient Ω U.u := by
  have h := congrArg (H01_gradient E.ambient) (X.physicalInput J)
  simpa only [H01_inclusion_gradient] using h

theorem stage_unit (J : ℕ) :
    physicalEssentialSup (F.stage J).trial.D (X.stageInput J) = 1 := by
  calc
    physicalEssentialSup (F.stage J).trial.D (X.stageInput J) =
        physicalEssentialSup E.ambient (H01_inclusion (F.inner J) (X.stageInput J)) := by
      symm
      exact inclusion_eLpNorm (F.stage J).trial.D E.ambient (F.inner J) (X.stageInput J) ∞
    _ = physicalEssentialSup E.ambient (H01_inclusion E.control.originalInside U.u) := by
      rw [X.physicalInput]
    _ = physicalEssentialSup Ω U.u :=
      inclusion_eLpNorm Ω E.ambient E.control.originalInside U.u ∞
    _ = 1 := U.unit

/-- This identity is legal because the stage datum itself is H01 of
the computed domain.  No restriction of arbitrary ambient H01 data to
that smaller H01 space and no isotropic transport conjugacy is used. -/
theorem stage_ritz_identity (J : ℕ) :
    (F.stage J).ambientOperator E.ambient (F.inner J) hd
      (H01_inclusion E.control.originalInside U.u) =
    H01_inclusion (F.inner J) ((F.stage J).trial.ritz hd (X.stageInput J)) := by
  rw [← X.physicalInput J]
  letI := (F.stage J).trial.finite
  exact ambientTrialRitz_on_stage_input (F.stage J).trial.D E.ambient (F.inner J)
    (F.stage J).trial.V hd (F.stage J).trial.bounded (X.stageInput J)

theorem stage_growth
    (h : FixedInputGrowth F (H01_inclusion E.control.originalInside U.u)) :
    ∀ J, 1 ≤ J → C.signal*C.growth^J ≤
      (physicalEssentialSup (F.stage J).trial.D
        ((F.stage J).trial.ritz hd (X.stageInput J))).toReal := by
  intro J hJ
  have hbound := h J hJ
  rw [X.stage_ritz_identity J] at hbound
  simpa only [physicalEssentialSup, inclusion_eLpNorm] using hbound

/-- Every real logarithmic power is tested after this very same physical
input and actual selected stage sequence have already been fixed. -/
theorem stage_all_real_log_powers
    (h : FixedInputGrowth F (H01_inclusion E.control.originalInside U.u)) (p : ℝ) :
    Tendsto (fun J =>
      (physicalEssentialSup (F.stage J).trial.D
        ((F.stage J).trial.ritz hd (X.stageInput J))).toReal /
        (logScale E.ell (F.stage J).minimum)^p) atTop atTop := by
  have hlimit := h.all_real_log_powers p
  simpa only [X.stage_ritz_identity, physicalEssentialSup, inclusion_eLpNorm] using hlimit

include X in
theorem original_gradient_convergence :
    OriginalDomainGradientConverges Ω E.ambient E.control.originalInside F := by
  intro u
  apply Metric.tendsto_atTop.2
  intro δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (X.approximation u δ hδ)
  refine ⟨N,?_⟩
  intro J hJ
  obtain ⟨v,hv⟩ := hN J hJ
  letI := (F.stage J).trial.finite
  have hb := innerFiniteTrialRitz_best_approximation (F.stage J).trial.D E.ambient
    (F.inner J) (F.stage J).trial.V hd (F.stage J).trial.bounded
      (H01_inclusion E.control.originalInside u) v
  have herr := hb.trans_lt ((Geometry.gradient_le_graph_norm E.ambient
    (H01_inclusion E.control.originalInside u-(v : H01 E.ambient))).trans_lt hv)
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using! herr

include X in
theorem original_H01_convergence : ∀ u : H01 Ω, Tendsto (fun J =>
    ‖H01_inclusion E.control.originalInside u-
      (F.stage J).ambientOperator E.ambient (F.inner J) hd
        (H01_inclusion E.control.originalInside u)‖) atTop (𝓝 0) := by
  obtain ⟨K,hK,hbound⟩ := exists_H01_gradient_norm_equivalence hd E.ambient E.control.ambientBounded
  intro u
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun J => (hbound (H01_inclusion E.control.originalInside u-
      (F.stage J).ambientOperator E.ambient (F.inner J) hd
        (H01_inclusion E.control.originalInside u))).2)
  simpa only [mul_zero] using (X.original_gradient_convergence u).const_mul K

end PrescribedEntryExtras

/-- This is a concrete countable collection, not an arbitrary predicate
about a hoped-for output family.  Its entry-dependent ambients avoid an
unnecessary global bounded-envelope premise for the whole collection. -/
def PrescribedP27CommonInput (collection : ℕ → P27FamilyEntry Ω)
    (hd : 2 ≤ d) (ε : ℝ) : Prop :=
  ∃ center : E d, ∃ radius : ℝ, 0 < radius ∧
    closedBall center radius ⊆ (Ω : Set (E d)) ∧
    ∃ U : CommonInput Ω ε,
      U.accumulation = center ∧ tsupport U.value ⊆ closedBall center (radius/2) ∧
      (∀ x, U.value x ≤ 1) ∧
      ‖H01_gradient Ω U.u‖ < ε ∧
      ‖H01_gradient Ω U.u‖^2 ≤ (min 1 ε)^2/9 ∧
      ∀ a k : ℕ, 1 ≤ k →
        ∃ C : StructuralConstants d (collection a).ambient,
          tsupport U.value ⊆ C.support ∧ C.support ⊆ closedBall center (radius/2) ∧
          ∃ G : P27CompletionConstants, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
            ∃ F : StrongFamily (collection a).ambient k hd .nonnegative C
                (collection a).ell Λ ν,
              FixedInputGrowth F (H01_inclusion (collection a).control.originalInside U.u) ∧
              OriginalDomainGradientConverges Ω (collection a).ambient
                (collection a).control.originalInside F ∧
              Nonempty (PrescribedEntryExtras (collection a) U G k hd C Λ ν F)

namespace SuppliedLocalized.BandBanks
open RitzMain.Analysis.ScaleSelection AvailableScales
open scoped Classical

variable {hd : 2 ≤ d} (A : BandBanks Ω hd)

/-- The background is unchanged. Only its scalar data are bundled here. -/
def asEntry (a : ℕ) (ell : ℝ) (hell : 0 < ell) (hq : 1 ≤ A.q a)
    (D : DyadicSupply (A.B a) ell) (hsub : (A.B a).Subpower) : P27FamilyEntry Ω :=
  ⟨A.ambient a,A.q a,hq,A.B a,A.P a,ell,hell,D,hsub⟩

/-- Reindex the entire replacement type at once. The geometry and the
legal stage datum belong to exactly the same ambient operator. -/
theorem extras_of_linear {E : P27FamilyEntry Ω} {ε : ℝ} {U : CommonInput Ω ε}
    {G : P27CompletionConstants} {k : ℕ} {C : StructuralConstants d E.ambient}
    {Λ ν : ℝ} {F : StrongFamily E.ambient k hd .nonnegative C E.ell Λ ν}
    (index : ℕ → ℕ) (linear : ∃ b l, 1 ≤ l ∧ index = linearLevel b l)
    (R : ∀ J, OneHostReplacement (E.family.mesh (index J)))
    (stage : ∀ J, F.stage J = .mapped (E.family.domain (index J)) (R J).mesh)
    (metric : ∀ J, (R J).mesh.MetricBounds G.normalized)
    (second : ∀ J i x, x ∈ ((R J).mesh.T i).refCell →
      ‖iteratedFDeriv ℝ 2 ((R J).mesh.T i).forward x‖ ≤
        G.derivativeFactor*E.control.secondConstant*(diam ((R J).mesh.T i).cell)^2)
    (higher : ∀ j : ℕ, 2 ≤ j → j ≤ E.geometryDegree → ∀ J i x,
      x ∈ ((R J).mesh.T i).refCell →
      ‖iteratedFDeriv ℝ j ((R J).mesh.T i).forward x‖ ≤
        G.derivativeFactor*E.control.forwardConstant j*(diam ((R J).mesh.T i).cell)^j)
    (approx : P27OriginalApproximation E F)
    (input : ∀ J, ∃ v : H01 (F.stage J).trial.D, H01_inclusion (F.inner J) v =
      H01_inclusion E.control.originalInside U.u) :
    Nonempty (PrescribedEntryExtras E U G k hd C Λ ν F) := by
  obtain ⟨b,l,hl,rfl⟩ := linear
  choose v hv using input
  exact ⟨⟨b,l,hl,R,stage,metric,second,higher,approx,v,hv⟩⟩

def PairResult (E : P27FamilyEntry Ω) {ε : ℝ} (U : CommonInput Ω ε)
    (K : Set (RitzMain.Analysis.Sobolev.E d)) (k : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ C : StructuralConstants d E.ambient, tsupport U.value ⊆ C.support ∧ C.support ⊆ K ∧
    ∃ G : P27CompletionConstants, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily E.ambient k hd .nonnegative C E.ell Λ ν,
        FixedInputGrowth F (H01_inclusion E.control.originalInside U.u) ∧
        OriginalDomainGradientConverges Ω E.ambient E.control.originalInside F ∧
        Nonempty (PrescribedEntryExtras E U G k hd C Λ ν F)

theorem pair_result (hd3 : 3 ≤ d) (ε : ℝ) (hε : 0 < ε) (s : ℕ)
    (ell : ℝ) (hell : 0 < ell) (hq : 1 ≤ A.q (Nat.unpair s).2)
    (D : DyadicSupply (A.B (Nat.unpair s).2) ell) (hsub : (A.B (Nat.unpair s).2).Subpower) :
    PairResult (A.asEntry (Nat.unpair s).2 ell hell hq D hsub)
      (A.requestedInput ε hε hd3) A.G.common ((Nat.unpair s).1+1) hd := by
  classical
  let a := (Nat.unpair s).2
  let k := (Nat.unpair s).1+1
  let B := A.B a
  let P := A.P a
  let H := (A.H a).toHostSelection
  let bank := A.bank s
  let T := bank.constants
  let C := A.atPair s ell
  let U := A.requestedInput ε hε hd3
  let E₀ := A.asEntry a ell hell hq D hsub
  obtain ⟨Lnew,factor,hLnew,hfactor,start,hY⟩ := A.normalized_rows ε hε hd3 s ell
  let G : P27CompletionConstants := ⟨factor,hfactor,Lnew,hLnew⟩
  have hsupport : C.support = A.G.common := A.atPair_support s ell
  have hs : tsupport U.value ⊆ C.support :=
    (A.requestedInput_properties ε hε hd3).2.1.trans hsupport.symm.subset
  refine ⟨C,hs,hsupport.subset,G,?_⟩
  intro Λ ν hΛ hν
  let cut := A.cut (min 1 ε) (lt_min zero_lt_one hε)
  obtain ⟨t,N,_,hN,⟨W⟩⟩ := bandClock_exists hd B ell Λ ν T.alpha T.rho (T.normBase^2)
    hell hΛ hν T.alpha_pos T.rho_pos T.rho_lt_one D hsub
    bank.onset (A.H a).shift cut s 0 start
  let r := retainedRow cut s t
  let index : ℕ → ℕ := fun J => A.indexOnRow ε hε s t (2*J+N)
  let depth := fun J : ℕ => 2*J+N+1
  have hlinear : ∃ b l, 1 ≤ l ∧ index = linearLevel b l := by
    have hstep : 0 < (2 : ℕ)^(r+1)*4 := by positivity
    refine ⟨(A.H a).shift + 2^(r+1)*(2*N+1), 2^(r+1)*4, hstep, ?_⟩
    funext J
    change (A.H a).shift + 2^(r+1)*(2*(2*J+N)+1) = _
    unfold linearLevel
    ring
  let Y (J : ℕ) : A.Entry s Lnew factor (index J) (depth J) :=
    Classical.choose (hY t N hN J)
  have hfixed (J : ℕ) : C.signal*C.growth^J ≤ (A.currentOutput (Y J) U.u).toReal :=
    Classical.choose_spec (hY t N hN J)
  have hH (J : ℕ) : 0 < (B.mesh (index J)).maxDiameter :=
    (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh (index J))).2
  have hμ (J : ℕ) : 0 < (Y J).replacement.mesh.minDiameter :=
    (Geometry.FixedChart.diameters_pos (by omega : 0<d) (Y J).replacement.mesh).1
  have hmax (J : ℕ) : 0 ≤ (Y J).replacement.mesh.maxDiameter :=
    (Geometry.FixedChart.diameters_pos (by omega : 0<d) (Y J).replacement.mesh).2.le

  have hgradeOld (J : ℕ) : Λ*((B.mesh (index J)).maxDiameter)^ν ≤
      (Y J).replacement.mesh.minDiameter := by
    have hp : T.rho^(depth J) ≤ 1 := pow_le_one₀ T.rho_pos.le T.rho_lt_one.le
    have hα : T.alpha*T.rho^(depth J) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hp T.alpha_pos.le).trans (by simpa only [mul_one] using T.alpha_le_one)
    have hμold := (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh (index J))).1
    have hbudget : Λ*((B.mesh (index J)).maxDiameter)^ν ≤
        T.alpha*(B.mesh (index J)).minDiameter*T.rho^(depth J) := W.minimumBudget J
    refine hbudget.trans ((le_min ?_ ?_).trans (Y J).minimum)
    · calc
        _ = T.alpha*T.rho^(depth J)*(B.mesh (index J)).minDiameter := by ring
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hα hμold.le
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hostSize_bounds B H (index J)).1 T.alpha_pos.le)
        (pow_nonneg T.rho_pos.le _)
  have hgrade (J : ℕ) : Λ*((Y J).replacement.mesh.maxDiameter)^ν ≤
      (Y J).replacement.mesh.minDiameter :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hmax J) (Y J).replacement.maximumUpper (by linarith : 0≤ν))
      hΛ.le).trans (hgradeOld J)
  have hsmall (J : ℕ) : (B.mesh (index J)).maxDiameter ≤ ell := by
    apply SuppliedScale.size_le_unit_of_time_nonneg hell (hH J)
    have hh := (le_div_iff₀ log_two_pos).mp (W.time_nonneg J)
    simpa only [zero_mul] using! hh
  obtain ⟨L,hL,hlogBound⟩ := SuppliedWindow.exists_linear_log_constant hell hΛ
    (zero_lt_one.trans hν) W.linearConstant_pos
  have hlog (J : ℕ) : logScale ell (Y J).replacement.mesh.minDiameter ≤ L*(1+(J : ℝ)) :=
    hlogBound J _ _ (hH J) (hsmall J)
      ((Y J).replacement.mesh.minDiameter_le_maxDiameter.trans (Y J).replacement.maximumUpper)
      (hgradeOld J) (W.linearTime J)
  have hgrowth (J : ℕ) : C.signal*C.growth^J ≤ ((Y J).certificate.output hd).toReal := by
    have hh := ((Y J).certificate.output_bound hd T.reaction_pos).2
    have hpow : T.gamma^J ≤ T.gamma^(depth J) :=
      pow_le_pow_right₀ T.gamma_gt_one.le (by unfold depth; omega)
    calc
      _ ≤ (T.signal/T.reaction)*T.gamma^(depth J) :=
        mul_le_mul_of_nonneg_left hpow (div_pos T.signal_pos T.reaction_pos).le
      _ = T.signal*T.gamma^(depth J)/T.reaction := by ring
      _ ≤ _ := hh
  have henergy (J : ℕ) :
      ‖H01_gradient (B.domain (index J)) (H01_test _ (Y J).certificate.input)‖ ≤
        C.sourceEnergy * (1/2 : ℝ)^J := by
    apply (SuppliedPolynomial.normalized_energy_decay (Y J) hd3 hell
      (W.time_nonneg J) (W.energyGate J)).trans
    have hpow : (1/2 : ℝ)^(depth J) ≤ (1/2 : ℝ)^J :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold depth; omega)
    exact mul_le_mul_of_nonneg_left hpow C.sourceEnergy_nonneg
  have hcofinal : Tendsto index atTop atTop := by
    obtain ⟨b,l,hl,he⟩ := hlinear
    rw [he]
    exact linearLevel_tendsto b l hl
  have hmaxlim : Tendsto (fun J => (Y J).replacement.mesh.maxDiameter) atTop (𝓝 0) :=
    squeeze_zero hmax (fun J => (Y J).replacement.maximumUpper) (B.fine.comp hcofinal)
  have hcontains (J : ℕ) : A.G.common ⊆ (B.domain (index J) : Set (E d)) :=
    (A.H a).available (siblingLevel r (2*J+N))
  let F : StrongFamily (A.ambient a) k hd .nonnegative C ell Λ ν := {
    stage := fun J => .mapped (B.domain (index J)) (Y J).replacement.mesh
    inner := fun J => B.inside (index J)
    source := fun J => (Y J).certificate.input
    sourceSupport := fun J => (Y J).certificate.support
    supportInside := fun J => hsupport.subset.trans (hcontains J)
    sourceSign := fun _ J => (Y J).positive
    sourceUnit := fun J => (Y J).certificate.unit
    shape := fun J => (Y J).shape
    minimumPos := fun J _ => hμ J
    grading := fun J _ => hgrade J
    maximumTendsToZero := hmaxlim
    logConstant := L
    logConstant_pos := hL
    linearLog := fun J _ => hlog J
    growth := fun J _ => hgrowth J
    energy := fun _ J _ => henergy J
    allLogPowers := by
      intro p hp
      have hh := same_sequence_polylog (γ := C.growth) (c := C.signal) (B := L)
        (hMin := fun J => (Y J).replacement.mesh.minDiameter/ell)
        (inputNorm := fun _ => 1) (outputNorm := fun J => ((Y J).certificate.output hd).toReal)
        C.growth_gt_one C.signal_pos hL (fun _ _ => rfl)
        (fun J _ => hlog J) (fun J _ => hgrowth J) p hp
      simpa only [logScale,mul_one] using! hh.1 }
  have happrox : P27OriginalApproximation E₀ F :=
    SuppliedOriginalApproximation.original_approximation_on_replacements (by omega : 0 < d)
      B P k (Nat.succ_pos _) index hcofinal (fun J => (Y J).replacement)
  have extras : Nonempty (PrescribedEntryExtras E₀ U G k hd C Λ ν F) := by
    refine extras_of_linear (E := E₀) (F := F) (G := G) (U := U)
      index hlinear (fun J => (Y J).replacement) (fun _ => rfl)
      (fun J => (Y J).metric) (fun J => (Y J).secondDerivative)
      (fun j hj hjq J => (Y J).forwardDerivative j hj hjq) happrox ?_
    intro J
    exact A.physicalInput_of_common (min 1 ε) (lt_min zero_lt_one hε) hd3
      (min_le_left _ _) a (index J) (hcontains J)
  exact ⟨F,fun J _ => hfixed J,(Classical.choice extras).original_gradient_convergence,extras⟩

end SuppliedLocalized.BandBanks

open SuppliedLocalized

theorem prescribed_P27_input_catalogue (hd3 : 3 ≤ d)
    (hne : (Ω : Set (E d)).Nonempty) (collection : ℕ → P27FamilyEntry Ω)
    (ε : ℝ) (hε : 0 < ε) :
    PrescribedP27CommonInput collection (by omega) ε := by
  let ambient (a : ℕ) := (collection a).ambient
  let B (a : ℕ) : SuppliedMappedFamily (ambient a) := (collection a).family
  let q (a : ℕ) := (collection a).geometryDegree
  let P (a : ℕ) : ControlledPolynomialSupply Ω (B a) (q a) := (collection a).control
  let ell (a : ℕ) := (collection a).ell
  let D (a : ℕ) : DyadicSupply (B a) (ell a) := (collection a).dyadic
  obtain ⟨G,H,_,_⟩ := movingBandHosts_exists (by omega : 0 < d) hne ambient B q ell P D
  let hd : 2 ≤ d := by omega
  let A := bandBanksOfSelections hd G ambient B q P H
  let U := A.requestedInput ε hε hd3
  obtain ⟨hc,hs,hv,hen,hsq⟩ := A.requestedInput_properties ε hε hd3
  refine ⟨G.center,G.radius,G.positive,G.inside,U,hc,hs,hv,hen,hsq,?_⟩
  intro a k hk
  cases k with
  | zero => omega
  | succ k =>
    have hpair : ∀ s : ℕ, BandBanks.PairResult (collection (Nat.unpair s).2)
        U G.common ((Nat.unpair s).1+1) hd := by
      intro s
      let e := collection (Nat.unpair s).2
      exact A.pair_result hd3 ε hε s e.ell e.ell_pos e.geometryDegree_pos e.dyadic e.subpower
    have h := hpair (Nat.pair k a)
    rw [Nat.unpair_pair] at h
    exact h

theorem I06 (hd3 : 3 ≤ d) (hne : (Ω : Set (E d)).Nonempty)
    (collection : ℕ → P27FamilyEntry Ω) (ε : ℝ) (hε : 0 < ε) :
    PrescribedP27CommonInput collection (by omega) ε :=
  prescribed_P27_input_catalogue hd3 hne collection ε hε

end RitzPk.Completion.Public
