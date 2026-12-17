import RitzPk.FitV8Bands
import RitzPk.DomainV5Data
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric
open RitzPk.Completion.Inputs
open scoped Topology Distributions ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace SuppliedLocalized.BandBanks
open RitzMain.Analysis.ScaleSelection AvailableScales
open scoped Classical

variable {hd : 2 ≤ d} (A : BandBanks Ω hd)

set_option maxHeartbeats 3200000
def SeparatedPair (E : P27FamilyEntry Ω) {ε : ℝ} (U : CommonInput Ω ε)
    (K : Set (RitzMain.Analysis.Sobolev.E d)) (k : ℕ) (hd : 2 ≤ d) : Prop :=
  ∃ C : StructuralConstants d E.ambient, tsupport U.value ⊆ C.support ∧ C.support ⊆ K ∧
    ∃ G : P27CompletionConstants, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily E.ambient k hd .nonnegative C E.ell Λ ν,
        FixedInputGrowth F (H01_inclusion E.control.originalInside U.u) ∧
        DomainV5.BothInputs E.control.originalInside F ∧
        ∃ X : PrescribedEntryExtras E U G k hd C Λ ν F, SeparatedAt X

theorem separated_pair (hd3 : 3 ≤ d) (ε : ℝ) (hε : 0 < ε) (s : ℕ)
    (ell : ℝ) (hell : 0 < ell) (hq : 1 ≤ A.q (Nat.unpair s).2)
    (D : DyadicSupply (A.B (Nat.unpair s).2) ell) (hsub : (A.B (Nat.unpair s).2).Subpower) :
    SeparatedPair (A.asEntry (Nat.unpair s).2 ell hell hq D hsub)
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
  obtain ⟨Lnew,factor,hLnew,hfactor,start,hY⟩ := A.cell_rows ε hε hd3 s ell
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
    (Classical.choose_spec (hY t N hN J)).2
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
  have extras : ∃ X : PrescribedEntryExtras E₀ U G k hd C Λ ν F, SeparatedAt X := by
    refine separated_linear (E := E₀) (F := F) (G := G) (U := U)
      index hlinear (fun J => (Y J).replacement) (fun _ => rfl)
      (fun J => (Y J).metric) (fun J => (Y J).secondDerivative)
      (fun j hj hjq J => (Y J).forwardDerivative j hj hjq) happrox ?_ ?_ ?_
    · intro J
      exact A.physicalInput_of_common (min 1 ε) (lt_min zero_lt_one hε) hd3
        (min_le_left _ _) a (index J) (hcontains J)
    · rw [hsupport]
      exact A.located hε t N Y
    · exact fun j => (Classical.choose_spec (hY t N hN j)).1
  exact ⟨F,fun J _ => hfixed J,DomainV5.catalogue extras.choose,extras⟩

end SuppliedLocalized.BandBanks
end RitzPk.Completion.Public
