import RitzPk.Completion.Public.SuppliedWindowClock
import RitzPk.Completion.Public.SuppliedInsertionEstimates

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedWindow
open Filter Set SuppliedNormalized SuppliedInsertion AvailableScales
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open scoped Topology Distributions ENNReal

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def structuralConstants (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B)
    (hd : 2≤d) (P : InsertionBank B N k hd) (ell : ℝ) : StructuralConstants d Ω where
  support := N.compact
  compact := N.compactness
  inside := N.interior
  signal := P.constants.signal/P.constants.reaction
  growth := P.constants.gamma
  shape := P.constants.shape
  sourceEnergy := Real.sqrt (P.constants.energy^2*ell^(d-2))
  signal_pos := div_pos P.constants.signal_pos P.constants.reaction_pos
  growth_gt_one := P.constants.gamma_gt_one
  shape_pos := P.constants.shape_pos
  sourceEnergy_nonneg := Real.sqrt_nonneg _

/-- The index, both physical inequalities, and both logarithmic budgets
refer to the same actual old mesh. No comparison to the largest host is
assumed here. This permits a power-sized host at the grading endpoint. -/
structure Selection (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B)
    (hd : 2 ≤ d) (P : InsertionBank B N k hd) (ell Λ ν : ℝ) where
  index : ℕ → ℕ
  ready : ∀ J, P.onset ≤ index J
  cofinal : Tendsto index atTop atTop
  time_nonneg : ∀ J, 0 ≤ log₂ (ell/(B.mesh (index J)).maxDiameter)
  oldMinimum : ∀ J, Λ*((B.mesh (index J)).maxDiameter)^ν ≤ (B.mesh (index J)).minDiameter
  hostMinimum : ∀ J, Λ*((B.mesh (index J)).maxDiameter)^ν ≤
    P.constants.alpha*hostSize B N (index J)*P.constants.rho^J
  energyGate : ∀ J : ℕ, (max (log₂ (P.constants.normBase^2)) 0+2)*(J : ℝ) ≤
    log₂ (ell/(B.mesh (index J)).maxDiameter)
  linearConstant : ℝ
  linearConstant_pos : 0 < linearConstant
  linearTime : ∀ J, log₂ (ell/(B.mesh (index J)).maxDiameter) ≤ linearConstant*(1+(J : ℝ))

theorem assemble_selection (hd : 2 ≤ d) (B : SuppliedMappedFamily Ω)
    (N : NormalizedSupply B) (P : InsertionBank B N k hd)
    (ell Λ ν : ℝ) (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν)
    (W : Selection B N hd P ell Λ ν) :
    ∃ F : StrongFamily Ω k hd .nonnegative (structuralConstants B N hd P ell) ell Λ ν,
      ∃ R : ∀ J, OneHostReplacement (B.mesh (W.index J)),
        (∀ J, F.stage J = .mapped (B.domain (W.index J)) (R J).mesh) ∧
          ∀ J, (R J).host = N.host (W.index J) := by
  classical
  let C := structuralConstants B N hd P ell
  have hready := W.ready
  have hhost := W.hostMinimum
  let Q (J:ℕ) := P.insert (W.index J) (hready J) J
  have hH (J:ℕ) : 0<(B.mesh (W.index J)).maxDiameter :=
    (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh (W.index J))).2
  have hμ (J:ℕ) : 0<(Q J).replacement.mesh.minDiameter :=
    (Geometry.FixedChart.diameters_pos (by omega : 0<d) (Q J).replacement.mesh).1
  have hmax (J:ℕ) : 0≤(Q J).replacement.mesh.maxDiameter :=
    (Geometry.FixedChart.diameters_pos (by omega : 0<d) (Q J).replacement.mesh).2.le
  have hsmall (J:ℕ) : (B.mesh (W.index J)).maxDiameter≤ell := by
    apply SuppliedScale.size_le_unit_of_time_nonneg hell (hH J)
    change 0≤Real.log (ell/(B.mesh (W.index J)).maxDiameter)
    simpa only [zero_mul] using (le_div_iff₀ log_two_pos).mp (W.time_nonneg J)
  have hgradeOld (J:ℕ) : Λ*((B.mesh (W.index J)).maxDiameter)^ν≤
      (Q J).replacement.mesh.minDiameter :=
    (le_min (W.oldMinimum J) (hhost J)).trans (Q J).minimum
  have hgrade (J:ℕ) : Λ*((Q J).replacement.mesh.maxDiameter)^ν≤
      (Q J).replacement.mesh.minDiameter := by
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hmax J) (Q J).replacement.maximumUpper (by linarith : 0≤ν))
        hΛ.le).trans (hgradeOld J)
  obtain ⟨L,hL,hlog⟩ := exists_linear_log_constant hell hΛ
    (zero_lt_one.trans hν) W.linearConstant_pos
  have hlog' (J:ℕ) : logScale ell (Q J).replacement.mesh.minDiameter≤L*(1+(J:ℝ)) :=
    hlog J _ _ (hH J) (hsmall J)
      ((Q J).replacement.mesh.minDiameter_le_maxDiameter.trans
        (Q J).replacement.maximumUpper) (hgradeOld J) (W.linearTime J)
  have hgrowth (J:ℕ) : C.signal*C.growth^J≤((Q J).certificate.output hd).toReal := by
    have h := ((Q J).certificate.output_bound hd P.constants.reaction_pos).2
    change (P.constants.signal/P.constants.reaction)*P.constants.gamma^J≤_
    convert h using 1 <;> ring
  have hmaxlim : Tendsto (fun J => (Q J).replacement.mesh.maxDiameter) atTop (𝓝 0) := by
    apply squeeze_zero hmax (fun J => (Q J).replacement.maximumUpper)
    exact B.fine.comp W.cofinal
  let F : StrongFamily Ω k hd .nonnegative C ell Λ ν := {
    stage := fun J => .mapped (B.domain (W.index J)) (Q J).replacement.mesh
    inner := fun J => B.inside (W.index J)
    source := fun J => (Q J).certificate.input
    sourceSupport := fun J => (Q J).certificate.support
    supportInside := fun J => P.supportInside (W.index J) (hready J)
    sourceSign := fun _ J => (Q J).positive
    sourceUnit := fun J => (Q J).certificate.unit
    shape := fun J => (Q J).shape
    minimumPos := fun J _ => hμ J
    grading := fun J _ => hgrade J
    maximumTendsToZero := hmaxlim
    logConstant := L
    logConstant_pos := hL
    linearLog := fun J _ => hlog' J
    growth := fun J _ => hgrowth J
    energy := fun hd3 J _ => energy_decay hd3 (Q J) hell (W.time_nonneg J) (W.energyGate J)
    allLogPowers := by
      intro p hp
      have h := same_sequence_polylog (γ := C.growth) (c := C.signal) (B := L)
        (hMin := fun J => (Q J).replacement.mesh.minDiameter/ell)
        (inputNorm := fun _ => 1) (outputNorm := fun J => ((Q J).certificate.output hd).toReal)
        C.growth_gt_one C.signal_pos hL (fun _ _ => rfl)
        (fun J _ => hlog' J) (fun J _ => hgrowth J) p hp
      simpa only [logScale,mul_one] using! h.1 }
  exact ⟨F, (fun J => (Q J).replacement), (fun _ => rfl), fun J => (Q J).host_eq⟩

/-- Impose any eventual condition on every selected background, including
the first one. Both the stage and host refer to the insertion actually
used for the certificate at that depth. -/
theorem suppliedStrong_of_bank_with_host (hd : 2≤d) (B : SuppliedMappedFamily Ω)
    (N : NormalizedSupply B) (P : InsertionBank B N k hd)
    (ell : ℝ) (hell : 0<ell) (windows : UsefulWindows B ell)
    (coarseHost : ∃a:ℝ,0<a ∧ ∀ᶠi in atTop,
      a*(B.mesh i).maxDiameter≤hostSize B N i)
    (Good : ℕ → Prop) (hGood : ∀ᶠ i in atTop, Good i) :
    StrongTheorem Ω k hd .nonnegative ell (fun _ _ _ F =>
      ∃ index : ℕ → ℕ, Tendsto index atTop atTop ∧
        ∃ R : ∀ J, OneHostReplacement (B.mesh (index J)),
          (∀ J, F.stage J = .mapped (B.domain (index J)) (R J).mesh) ∧
            ∀ J, Good (index J) ∧ (R J).host = N.host (index J)) := by
  classical
  let C := structuralConstants B N hd P ell
  refine ⟨C,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨a,ha,hcoarse⟩ := coarseHost
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (hcoarse.and hGood)
  obtain ⟨W⟩ := exists_clock hd B ell Λ ν P.constants.alpha a P.constants.rho
    (P.constants.normBase^2) hell hΛ hν P.constants.alpha_pos ha P.constants.rho_pos
    (sq_pos_of_pos (zero_lt_one.trans P.constants.normBase_gt_one)) windows (max P.onset m₀)
  have hready (J:ℕ) : P.onset≤W.index J := (le_max_left _ _).trans (W.ready J)
  have htail (J : ℕ) := hm₀ (W.index J) ((le_max_right _ _).trans (W.ready J))
  have hhost (J:ℕ) : Λ*((B.mesh (W.index J)).maxDiameter)^ν≤
      P.constants.alpha*hostSize B N (W.index J)*P.constants.rho^J := by
    have hc := (htail J).1
    have hm := mul_le_mul_of_nonneg_left hc P.constants.alpha_pos.le
    have hp := mul_le_mul_of_nonneg_right hm (pow_pos P.constants.rho_pos J).le
    exact (W.hostMinimum J).trans (by simpa only [mul_assoc] using hp)
  let V : Selection B N hd P ell Λ ν := {
    index := W.index
    ready := hready
    cofinal := W.cofinal
    time_nonneg := W.time_nonneg
    oldMinimum := W.oldMinimum
    hostMinimum := hhost
    energyGate := W.energyGate
    linearConstant := W.linearConstant
    linearConstant_pos := W.linearConstant_pos
    linearTime := W.linearTime }
  obtain ⟨F,R,hstage,hname⟩ := assemble_selection hd B N P ell Λ ν hell hΛ hν V
  exact ⟨F,W.index,W.cofinal,R,hstage,fun J => ⟨(htail J).2,hname J⟩⟩

/-- Retain the original M07 bank theorem by forgetting the extra facts
about the chosen indices and the names of the replaced hosts. -/
theorem suppliedStrong_of_bank (hd : 2≤d) (B : SuppliedMappedFamily Ω)
    (N : NormalizedSupply B) (P : InsertionBank B N k hd)
    (ell : ℝ) (hell : 0<ell) (windows : UsefulWindows B ell)
    (coarseHost : ∃a:ℝ,0<a ∧ ∀ᶠi in atTop,
      a*(B.mesh i).maxDiameter≤hostSize B N i) :
    SuppliedStrong B k hd ell := by
  obtain ⟨C,hC⟩ := suppliedStrong_of_bank_with_host hd B N P ell hell windows coarseHost
    (fun _ => True) (Filter.Eventually.of_forall (fun _ => trivial))
  refine ⟨C,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,index,hcofinal,R,hstage,_⟩ := hC Λ ν hΛ hν
  exact ⟨F,index,hcofinal,R,hstage⟩

end RitzPk.Completion.Public.SuppliedWindow
