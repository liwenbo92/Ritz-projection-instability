import RitzPk.RawSupplyApplications

/-!
# Keeping the geometry and host of the M04 construction

The scheduling argument follows `SuppliedPolynomial.polynomial_completion_from_seed`.
Here the dependent output retains the exact normalized insertions,
their certificates, and the fixed choice of hosts. This permits applying
the inverse estimates uniformly to the very same completed meshes.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.AvailableScales
open Completion.Public.SuppliedLocalized Completion.Public.SuppliedPolynomial
open Set Filter Metric MeasureTheory
open scoped Topology Distributions ENNReal

variable {d k : ℕ} {O : TopologicalSpace.Opens (E d)}

structure Finished (S : Data O) (hd : 2 ≤ d) (H : HostSelection O (S.family (by omega)))
    (k : ℕ) (C : StructuralConstants d S.ambient) (G : P27CompletionConstants)
    (A : SuppliedNormalized.InsertionConstants) (Λ ν : ℝ) where
  family : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν
  (offset slope : ℕ)
  slope_pos : 1 ≤ slope
  insert : ∀ J, NormalizedInsertion (S.family (by omega)) (S.control (by omega)) H k hd A
    G.normalized G.derivativeFactor (linearLevel offset slope J) J
  stage : ∀ J, family.stage J = .mapped
    ((S.family (by omega)).domain (linearLevel offset slope J)) (insert J).replacement.mesh
  source : ∀ J, (family.source J : E d → ℝ) = ((insert J).certificate.input : E d → ℝ)
  hostInside : ∀ J, (((S.family (by omega)).mesh (linearLevel offset slope J)).T
    (insert J).replacement.host).cell ⊆ H.compact
  grading : ∀ J, Λ * ((family.stage J).maximum)^ν ≤ (family.stage J).minimum
  growth : ∀ J, C.signal*C.growth^J ≤ ((family.stage J).output hd (family.source J)).toReal
  approximation : P27OriginalApproximation (S.entry (by omega)) family
  gradient : OriginalDomainGradientConverges O S.ambient S.originalInside family

set_option maxHeartbeats 900000 in
/-- Any supplied choice of hosts that is eventually contained in a
fixed original compact set is admissible. In particular no comparison of
the host size with the maximum diameter is needed. -/
theorem M04_of_hosts (hd : 2 ≤ d) (S : Data O) (H : HostSelection O (S.family (by omega)))
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : StructuralConstants d S.ambient, C.support = H.compact ∧
    ∃ G : P27CompletionConstants, ∃ A : SuppliedNormalized.InsertionConstants,
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → Nonempty (Finished S hd H k C G A Λ ν) := by
  classical
  have hd' : 0 < d := by omega
  let B := S.family hd'
  let P := S.control hd'
  let ell := S.ell
  have hell : 0 < ell := S.ell_pos
  let D := S.clock hd'
  have subpower : B.Subpower := S.family_subpower hd'
  obtain ⟨seed⟩ := enclosedSeedExists d k hd hk
  obtain ⟨bank⟩ := localizedInsertionBank_of_enclosedSeed seed hd hk B P H
  obtain ⟨Lnew,factor,hLnew,hfactor,hinsert⟩ := normalized_insertions_exists hd B P H bank
  let C := structuralConstants B P H hd bank ell
  let G : P27CompletionConstants := ⟨factor,hfactor,Lnew,hLnew⟩
  refine ⟨C,rfl,G,bank.constants,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨W⟩ := clock_exists hd B ell Λ ν bank.constants.alpha bank.constants.rho
    (bank.constants.normBase^2) hell hΛ hν bank.constants.alpha_pos
    bank.constants.rho_pos bank.constants.rho_lt_one D subpower bank.onset
  let index := linearLevel W.linear.offset W.linear.slope
  let Y (J : ℕ) := Classical.choice (hinsert (index J) (W.linear.ready J) J)
  have hH (J : ℕ) : 0<(B.mesh (index J)).maxDiameter :=
    (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh (index J))).2
  have hμ (J : ℕ) : 0<(Y J).replacement.mesh.minDiameter :=
    (Geometry.FixedChart.diameters_pos (by omega : 0<d) (Y J).replacement.mesh).1
  have hmax (J : ℕ) : 0≤(Y J).replacement.mesh.maxDiameter :=
    (Geometry.FixedChart.diameters_pos (by omega : 0<d) (Y J).replacement.mesh).2.le
  have hgradeOld (J : ℕ) : Λ*((B.mesh (index J)).maxDiameter)^ν≤
      (Y J).replacement.mesh.minDiameter :=
    actual_minimum_budget hd B W bank.constants.alpha_pos bank.constants.alpha_le_one
      bank.constants.rho_pos bank.constants.rho_lt_one.le J
      (hostSize_bounds B H (index J)).1 (Y J).minimum
  have hgrade (J : ℕ) : Λ*((Y J).replacement.mesh.maxDiameter)^ν≤
      (Y J).replacement.mesh.minDiameter :=
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hmax J) (Y J).replacement.maximumUpper (by linarith : 0≤ν))
      hΛ.le).trans (hgradeOld J)
  have hsmall (J : ℕ) : (B.mesh (index J)).maxDiameter≤ell := by
    apply SuppliedScale.size_le_unit_of_time_nonneg hell (hH J)
    have hh := (le_div_iff₀ log_two_pos).mp (W.linear.time_nonneg J)
    simpa only [zero_mul] using! hh
  obtain ⟨L,hL,hlogBound⟩ := SuppliedWindow.exists_linear_log_constant hell hΛ
    (zero_lt_one.trans hν) W.linear.linearConstant_pos
  have hlog (J : ℕ) : logScale ell (Y J).replacement.mesh.minDiameter≤L*(1+(J : ℝ)) :=
    hlogBound J _ _ (hH J) (hsmall J)
      ((Y J).replacement.mesh.minDiameter_le_maxDiameter.trans (Y J).replacement.maximumUpper)
      (hgradeOld J) (W.linear.linearTime J)
  have hgrowth (J : ℕ) : C.signal*C.growth^J≤((Y J).certificate.output hd).toReal := by
    have hh := ((Y J).certificate.output_bound hd bank.constants.reaction_pos).2
    change (bank.constants.signal/bank.constants.reaction)*bank.constants.gamma^J≤_
    convert hh using 1
    ring
  have hcofinal : Tendsto index atTop atTop :=
    linearLevel_tendsto W.linear.offset W.linear.slope W.linear.slope_pos
  have hmaxlim : Tendsto (fun J=>(Y J).replacement.mesh.maxDiameter) atTop (𝓝 0) :=
    squeeze_zero hmax (fun J=>(Y J).replacement.maximumUpper) (B.fine.comp hcofinal)
  let F : StrongFamily S.ambient k hd .nonnegative C ell Λ ν := {
    stage := fun J=>.mapped (B.domain (index J)) (Y J).replacement.mesh
    inner := fun J=>B.inside (index J)
    source := fun J=>(Y J).certificate.input
    sourceSupport := fun J=>(Y J).certificate.support
    supportInside := fun J=>bank.supportInside (index J) (W.linear.ready J)
    sourceSign := fun _ J=>(Y J).positive
    sourceUnit := fun J=>(Y J).certificate.unit
    shape := fun J=>(Y J).shape
    minimumPos := fun J _=>hμ J
    grading := fun J _=>hgrade J
    maximumTendsToZero := hmaxlim
    logConstant := L
    logConstant_pos := hL
    linearLog := fun J _=>hlog J
    growth := fun J _=>hgrowth J
    energy := fun hd3 J _=>normalized_energy_decay (Y J) hd3 hell
      (W.linear.time_nonneg J) (W.linear.energyGate J)
    allLogPowers := by
      intro p hp
      have hh := same_sequence_polylog (γ := C.growth) (c := C.signal) (B := L)
        (hMin := fun J=>(Y J).replacement.mesh.minDiameter/ell)
        (inputNorm := fun _=>1) (outputNorm := fun J=>((Y J).certificate.output hd).toReal)
        C.growth_gt_one C.signal_pos hL (fun _ _=>rfl)
        (fun J _=>hlog J) (fun J _=>hgrowth J) p hp
      simpa only [logScale,mul_one] using! hh.1 }
  refine ⟨⟨F,W.linear.offset,W.linear.slope,W.linear.slope_pos,Y,fun _ => rfl,fun _ => rfl,
    ?_,hgrade,hgrowth,?_,?_⟩⟩
  · intro J
    rw [show (Y J).replacement.host = H.host (index J) from (Y J).host_eq]
    exact bank.hostInside (index J) (W.linear.ready J)
  · exact SuppliedOriginalApproximation.original_approximation_on_replacements hd'
      B P k hk index hcofinal (fun J => (Y J).replacement)
  · exact SuppliedOriginalApproximation.gradientConverges_on_original_replacements
      hd B P k hk index hcofinal (fun J => (Y J).replacement)

/-- With no hosts supplied, a common compact support and a selection of
actual cells can be fixed before the solution degree. -/
theorem M04_geometric (hd : 2 ≤ d) (hne : (O : Set (E d)).Nonempty) (S : Data O) :
    ∃ H : HostSelection O (S.family (by omega)), ∀ k, 1 ≤ k →
      ∃ C : StructuralConstants d S.ambient, C.support = H.compact ∧
      ∃ G : P27CompletionConstants, ∃ A : SuppliedNormalized.InsertionConstants,
        ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → Nonempty (Finished S hd H k C G A Λ ν) := by
  obtain ⟨H⟩ := hostSelection_exists (S.family (by omega)) (S.control (by omega)) hne
  exact ⟨H,M04_of_hosts hd S H⟩

namespace Finished
variable {S : Data O} {hd : 2 ≤ d} {H : HostSelection O (S.family (by omega))}
  {C : StructuralConstants d S.ambient} {G : P27CompletionConstants}
  {A : SuppliedNormalized.InsertionConstants} {Λ ν : ℝ} (F : Finished S hd H k C G A Λ ν)

/-- The same metadata finance both the forward powers and all the
estimates in `Data.completedBudget`, at every requested order. -/
theorem jets (J : ℕ) :
    Jets (F.insert J).replacement.mesh S.q G.normalized (S.coefficients G) where
  metric := (F.insert J).metric
  small := (F.insert J).replacement.maximumUpper.trans
    ((S.plan (by omega)).small (linearLevel F.offset F.slope J))
  polynomial := (F.insert J).polynomial
  higher := by
    intro j hj hjq i x hx
    unfold Data.coefficients
    rw [← S.forward_eq (by omega) hj hjq]
    exact (F.insert J).forwardDerivative j hj hjq i x (interior_subset hx)

theorem inverse (J r : ℕ) (hr : 1 ≤ r) (hrq : r ≤ S.q+1)
    (i : Fin (F.insert J).replacement.mesh.n) (x : E d)
    (hx : x ∈ ((F.insert J).replacement.mesh.T i).cell) :
    ‖iteratedFDeriv ℝ r (((F.jets J).mesh (by omega)).T i).inverse x‖ ≤
      (S.completedBudget (by omega) G (Nat.succ_pos S.q)).constants.inverse r *
        diam ((F.insert J).replacement.mesh.T i).cell ^ (-(r : ℝ)) :=
  (S.completedBudget (by omega) G (Nat.succ_pos S.q)).inverse_bound
    (F.jets J) r hr hrq i x hx

theorem original_levels :
    ∃ R : ∀ J, OneHostReplacement
        (S.mesh (linearLevel ((S.plan (by omega)).shift + F.offset) F.slope J)),
      (∀ J, F.family.stage J = .mapped
        (S.domain (linearLevel ((S.plan (by omega)).shift + F.offset) F.slope J))
        (R J).mesh) ∧ (∀ J, Jets (R J).mesh S.q G.normalized (S.coefficients G)) := by
  rw [translated_linear]
  exact ⟨fun J => (F.insert J).replacement,F.stage,F.jets⟩

theorem original_H01_convergence (u : H01 O) : Tendsto (fun J =>
    ‖H01_inclusion S.originalInside u -
      (F.family.stage J).ambientOperator S.ambient (F.family.inner J) hd
        (H01_inclusion S.originalInside u)‖) atTop (𝓝 0) := by
  obtain ⟨K,_,hbound⟩ := exists_H01_gradient_norm_equivalence hd S.ambient S.bounded
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun J => (hbound (H01_inclusion S.originalInside u -
      (F.family.stage J).ambientOperator S.ambient (F.family.inner J) hd
        (H01_inclusion S.originalInside u))).2)
  simpa only [mul_zero] using (F.gradient u).const_mul K

end Finished
end RitzPk.RawSupply
