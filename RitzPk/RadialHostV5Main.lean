import RitzPk.RadialHostV5Local
import RitzPk.RadialHostV5Separation

noncomputable section
set_option autoImplicit false

namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.AvailableScales
open Completion.Public.SuppliedLocalized Completion.Public.SuppliedPolynomial
open Set Filter Metric MeasureTheory
open scoped Topology Distributions ENNReal

variable {d k : ℕ} {O : TopologicalSpace.Opens (E d)}

def Localized {S : Data O} {hd : 2 ≤ d} {H : HostSelection O (S.family (by omega))}
    {C : StructuralConstants d S.ambient} {G : P27CompletionConstants}
    {A : SuppliedNormalized.InsertionConstants} {Λ ν : ℝ} (Y : Finished S hd H k C G A Λ ν) : Prop :=
  let cell (j : ℕ) := (((S.family (by omega)).mesh (linearLevel Y.offset Y.slope j)).T
      (Y.insert j).replacement.host).cell
  Nonempty (SeparatedHosts O H.compact cell) ∧
    ∀ j, tsupport (Y.family.source j : E d → ℝ) ⊆ interior (cell j)

/-- Keep the local dual through the change of reference simplex. -/
def Paired {S : Data O} {hd : 2 ≤ d} {H : HostSelection O (S.family (by omega))}
    {C : StructuralConstants d S.ambient} {G : P27CompletionConstants}
    {A : SuppliedNormalized.InsertionConstants} {Λ ν : ℝ} (Y : Finished S hd H k C G A Λ ν) : Prop :=
  C.signal = A.signal / A.reaction ∧ C.growth = A.gamma ∧
  ∀ j, let m := linearLevel Y.offset Y.slope j
       Nonempty (Geometry.SuppliedNormalized.PlacedLocality (Y.insert j).certificate
         ⟨interior (((S.family (by omega)).mesh m).T (H.host m)).cell, isOpen_interior⟩)

set_option maxHeartbeats 2500000 in
theorem M04_radial (hd : 2 ≤ d) (S : Data O) (H : HostSelection O (S.family (by omega)))
    {N : ℕ} {x : E d} {b : ℝ} (h : RadialHosts H N x b) (hx : x ∈ (O : Set (E d))) (hb : 0 < b)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : StructuralConstants d S.ambient, C.support = H.compact ∧
    ∃ G : P27CompletionConstants, ∃ A : SuppliedNormalized.InsertionConstants,
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → ∃ Y : Finished S hd H k C G A Λ ν, Localized Y ∧ DomainV5.BothInputs S.originalInside Y.family ∧ Paired Y := by
  classical
  have hd' : 0 < d := by omega
  let B := S.family hd'
  let P := S.control hd'
  let ell := S.ell
  have hell : 0 < ell := S.ell_pos
  let D := S.clock hd'
  have subpower : B.Subpower := S.family_subpower hd'
  obtain ⟨seed⟩ := enclosedSeedExists d k hd hk
  obtain ⟨⟨bank,loc⟩⟩ := localizedInsertionBankWithLocality_of_enclosedSeed seed hd hk B P H
  obtain ⟨Lnew,factor,hLnew,hfactor,hinsert⟩ := local_insertions hd B P H bank
  let C := structuralConstants B P H hd bank ell
  let G : P27CompletionConstants := ⟨factor,hfactor,Lnew,hLnew⟩
  refine ⟨C,rfl,G,bank.constants,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨W⟩ := clock_exists hd B ell Λ ν bank.constants.alpha bank.constants.rho
    (bank.constants.normBase^2) hell hΛ hν bank.constants.alpha_pos
    bank.constants.rho_pos bank.constants.rho_lt_one D subpower (max N bank.onset)
  let index := linearLevel W.linear.offset W.linear.slope
  have hr (j : ℕ) : bank.onset ≤ index j := (le_max_right _ _).trans (W.linear.ready j)
  choose Y hy hz using fun J => hinsert (index J) (hr J) J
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
    supportInside := fun J=>bank.supportInside (index J) (hr J)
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
  have hin (j : ℕ) := bank.hostInside (index j) (hr j)
  have he (j : ℕ) : (Y j).replacement.host = H.host (index j) := (Y j).host_eq
  let Z : Finished S hd H k C G bank.constants Λ ν :=
    ⟨F,W.linear.offset,W.linear.slope,W.linear.slope_pos,Y,fun _ => rfl,fun _ => rfl,
      fun j => by rw [he j]; exact hin j,hgrade,hgrowth,
      SuppliedOriginalApproximation.original_approximation_on_replacements hd'
        B P k hk index hcofinal (fun J => (Y J).replacement),
      SuppliedOriginalApproximation.gradientConverges_on_original_replacements
        hd B P k hk index hcofinal (fun J => (Y J).replacement)⟩
  have hs : StrictMono index := fun i j hij =>
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij W.linear.slope_pos) _
  have hn (j : ℕ) : N ≤ index j := (le_max_left _ _).trans (W.linear.ready j)
  refine ⟨Z,?_,DomainV5.bothInputs S.bounded Z.gradient,rfl,rfl,fun j =>
    ⟨(loc (index j) (hr j) j).repack (Y j).certificate (hy j) (hz j)⟩⟩
  have eq : (fun j => ((B.mesh (index j)).T (Y j).replacement.host).cell) =
      (fun j => ((B.mesh (index j)).T (H.host (index j))).cell) := by
    funext j
    rw [he j]
  unfold Localized
  change Nonempty (SeparatedHosts O H.compact
    (fun j => ((B.mesh (index j)).T (Y j).replacement.host).cell)) ∧
    ∀ j, tsupport ((Y j).certificate.input : E d → ℝ) ⊆
      interior (((B.mesh (index j)).T (Y j).replacement.host).cell)
  constructor
  · rw [eq]
    exact radialSeparation h hx hb hs hn hin
  · intro j
    rw [he j,hy j]
    exact (loc (index j) (hr j) j).input_support

theorem supplied_separated (hd : 2 ≤ d) (hne : (O : Set (E d)).Nonempty) (S : Data O) :
    ∃ H : HostSelection O (S.family (by omega)), ∀ k, 1 ≤ k →
      ∃ C : StructuralConstants d S.ambient, C.support = H.compact ∧
      ∃ G : P27CompletionConstants, ∃ A : SuppliedNormalized.InsertionConstants,
        ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ Y : Finished S hd H k C G A Λ ν, Localized Y ∧ DomainV5.BothInputs S.originalInside Y.family := by
  obtain ⟨H,_,_,_,hx,hb,h⟩ := radialSelection (by omega : 0 < d) hne S
  refine ⟨H,?_⟩
  intro k hk
  obtain ⟨C,hC,G,A,hA⟩ := M04_radial hd S H h hx hb k hk
  refine ⟨C,hC,G,A,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨Y,hl,hb,_⟩ := hA Λ ν hΛ hν
  exact ⟨Y,hl,hb⟩

end RitzPk.RawSupply
