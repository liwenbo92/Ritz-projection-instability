import RitzPk.Completion.Public.SuppliedLogLiminf
import RitzPk.Completion.Public.SuppliedNormalizedConstruction

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedCofinal
open Filter Set AvailableScales SuppliedNormalized SuppliedInsertion
open RitzMain.Analysis.Sobolev
open scoped Topology Distributions ENNReal

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def PositiveLocal {B : SuppliedMappedFamily Ω} {hd : 2 ≤ d} {ell : ℝ}
    (N : NormalizedSupply B) (F : CofinalReplacementFamily B k hd ell) : Prop :=
  F.support = N.compact ∧
  (∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (F.index ∘ φ)) ∧
  ∀ j, (F.replace j).host = N.host (F.index j) ∧
    (∀ x, 0 ≤ (F.certificate j).input x) ∧
    tsupport ((F.certificate j).input : E d → ℝ) ⊆
      interior (((B.mesh (F.index j)).T (N.host (F.index j))).cell)

set_option maxHeartbeats 1000000 in
theorem cofinalPositive (hd : 2≤d) (B : SuppliedMappedFamily Ω)
    (N : NormalizedSupply B) (P : InsertionBank B N k hd)
    (loc : P.Locality) (ell : ℝ) (hell : 0<ell) (hsub : CofinalSubpower B ell) :
    ∃ F : CofinalReplacementFamily B k hd ell, PositiveLocal N F := by
  classical
  obtain ⟨W⟩ := exists_clock hd B ell (P.constants.normBase^2) hell hsub P.onset
  let Q (j:ℕ) := P.insert (W.index j) (W.ready j) (W.depth j)
  have hsignal (j:ℕ) : P.constants.signal*P.constants.gamma^j≤
      P.constants.signal*P.constants.gamma^(W.depth j) :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ P.constants.gamma_gt_one.le (W.depthAboveLabel j))
      P.constants.signal_pos.le
  let Z (j:ℕ) : SignedStageCertificate ((Q j).replacement.mesh.pkStage k) N.compact
      (P.constants.signal*P.constants.gamma^j) P.constants.reaction :=
    (Q j).certificate.weakenSignal (hsignal j)
  have henergy (hd3:3≤d) (j:ℕ) :
      ‖H01_gradient (B.domain (W.index j)) (H01_test _ (Z j).input)‖≤
        Real.sqrt (P.constants.energy^2*ell^(d-2))*(1/2:ℝ)^j := by
    have htime : 0≤log₂ (ell/(B.mesh (W.index j)).maxDiameter) :=
      div_nonneg (zero_le_one.trans (W.lowerTime j)) log_two_pos.le
    have hn := energy_decay hd3 (Q j) hell htime (W.energyGate j)
    have hp : (1/2:ℝ)^(W.depth j)≤(1/2:ℝ)^j :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (W.depthAboveLabel j)
    exact hn.trans (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))
  refine ⟨{
    index := W.index
    cofinal := W.cofinal
    replace := fun j => (Q j).replacement
    support := N.compact
    compact := N.compactness
    supportInside := N.interior
    signal := P.constants.signal
    growth := P.constants.gamma
    reaction := P.constants.reaction
    shape := P.constants.shape
    signal_pos := P.constants.signal_pos
    growth_gt_one := P.constants.gamma_gt_one
    reaction_pos := P.constants.reaction_pos
    shape_pos := P.constants.shape_pos
    certificate := Z
    shapeBound := fun j => (Q j).shape
    supportInStage := fun j => P.supportInside (W.index j) (W.ready j)
    everyGrading := every_grading hd hell W Q
    allLogPowers := ?_
    logSignal := (P.constants.signal/P.constants.reaction)/P.constants.gamma
    logExponent := Real.log P.constants.gamma/logConstant P.constants
    logSignal_pos := div_pos (div_pos P.constants.signal_pos P.constants.reaction_pos)
      (zero_lt_one.trans P.constants.gamma_gt_one)
    logExponent_pos := div_pos (Real.log_pos P.constants.gamma_gt_one)
      (logConstant_pos P.constants)
    logarithmicGrowth := ?_
    energyConstant := Real.sqrt (P.constants.energy^2*ell^(d-2))
    energyConstant_nonneg := Real.sqrt_nonneg _
    energy := henergy },?_⟩
  · intro p hp
    simpa only [Z,SignedStageCertificate.output_weakenSignal] using all_log_powers hd hell W Q p hp
  · exact Eventually.of_forall (fun j => by
      simpa only [Z,SignedStageCertificate.output_weakenSignal] using
        actual_logarithmic_growth hd hell W j (Q j))

  · refine ⟨rfl, strictMono_subseq_of_tendsto_atTop W.cofinal,?_⟩
    intro j
    exact ⟨(Q j).host_eq,(Q j).positive,(loc _ (W.ready j) (W.depth j)).input_support⟩

theorem sparse_iff (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B) (ell : ℝ) (hell : 0 < ell) :
    Filter.liminf (meshLogRatio B ell) atTop = 1 ↔
      ∃ F : CofinalReplacementFamily B k hd ell, PositiveLocal N F := by
  constructor
  · intro h
    obtain ⟨⟨P,loc⟩⟩ := normalizedInsertionBankWithLocality_exists hd k hk B N
    exact cofinalPositive hd B N P loc ell hell ((M06_liminf_iff (by omega) B ell hell).mp h)
  · rintro ⟨F,_⟩
    exact M06_liminf_of_operation (by omega) B ell hell F.index F.cofinal F.replace F.everyGrading

end RitzPk.Completion.Public.SuppliedCofinal
