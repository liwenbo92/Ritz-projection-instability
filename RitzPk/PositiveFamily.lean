import RitzPk.PositiveProjection

/-!
# Positive lifts with constants fixed before grading
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PositiveTests
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Completion
open scoped Classical ENNReal Topology Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ} {sign : SourceSign} {hd : 2 ≤ d}

structure Buffer (C : StructuralConstants d Ω) where
  U : TopologicalSpace.Opens (E d)
  contains : C.support ⊆ (U : Set (E d))
  compact : IsCompact (closure (U : Set (E d)))
  inside : closure (U : Set (E d)) ⊆ (Ω : Set (E d))

theorem buffer_exists (C : StructuralConstants d Ω) : Nonempty (Buffer C) := by
  obtain ⟨U,ho,hc,hi,hk⟩ :=
    exists_open_between_and_isCompact_closure C.compact Ω.isOpen C.inside
  exact ⟨⟨⟨U,ho⟩,hc,hk,hi⟩⟩

namespace Buffer
variable (A : Buffer C)

def constants : StructuralConstants d Ω where
  support := closure (A.U : Set (E d))
  compact := A.compact
  inside := A.inside
  signal := C.signal / 5
  growth := C.growth
  shape := C.shape
  sourceEnergy := 3*C.sourceEnergy + 2
  signal_pos := div_pos C.signal_pos (by norm_num)
  growth_gt_one := C.growth_gt_one
  shape_pos := C.shape_pos
  sourceEnergy_nonneg := by linarith [C.sourceEnergy_nonneg]

theorem lift_stage (T : PhysicalStage d k) (hd : 2 ≤ d)
    (w : TestFunction T.trial.D ℝ ⊤) (hs : tsupport (w : E d → ℝ) ⊆ C.support)
    (hw : T.sourceNorm w = 1) (n : ℕ) :
    ∃ v : TestFunction T.trial.D ℝ ⊤, tsupport (v : E d → ℝ) ⊆ A.constants.support ∧
      (∀ x, 0 ≤ v x) ∧ T.sourceNorm v = 1 ∧
      (energy w ≤ C.sourceEnergy * (1 / 2 : ℝ)^n →
        energy v ≤ A.constants.sourceEnergy * (1 / 2 : ℝ)^n) ∧
      (T.output hd w).toReal / 5 ≤ (T.output hd v).toReal ∧
      (C.signal*C.growth^n ≤ (T.output hd w).toReal →
        A.constants.signal*A.constants.growth^n ≤ (T.output hd v).toReal) := by
  obtain ⟨v,hv,hn,hu,he,ho⟩ := positive T hd w (hs.trans A.contains) hw
    (show 0 < (1 / 2 : ℝ)^n by positivity)
  refine ⟨v,hv.trans subset_closure,hn,hu,?_,ho,?_⟩
  · intro h
    change energy v ≤ (3*C.sourceEnergy+2) * (1 / 2 : ℝ)^n
    linarith
  · intro h
    change C.signal / 5 * C.growth^n ≤ _
    linarith

theorem strong (F : StrongFamily Ω k hd sign C ell Λ ν)
    (hi : ∀ j, A.constants.support ⊆ ((F.stage j).trial.D : Set (E d))) :
    ∃ G : StrongFamily Ω k hd .nonnegative A.constants ell Λ ν, G.stage = F.stage ∧
      G.logConstant = F.logConstant ∧
      (F.H01Approximation → G.H01Approximation) ∧ (F.H01Converges → G.H01Converges) ∧
      ∀ j, ((F.stage j).output hd (F.source j)).toReal / 5 ≤
        ((G.stage j).output hd (G.source j)).toReal := by
  choose v hs hn hu he ho hg using fun j =>
    A.lift_stage (F.stage j) hd (F.source j) (F.sourceSupport j) (F.sourceUnit j) j
  have hlog (p : ℝ) (hp : 0 ≤ p) : Tendsto (fun j =>
      ((F.stage j).output hd (v j)).toReal/(logScale ell (F.stage j).minimum)^p)
      atTop atTop := by
    apply tendsto_atTop_mono' atTop _ ((F.allLogPowers p hp).const_mul_atTop
      (by norm_num : (0:ℝ) < 1/5))
    filter_upwards with j
    have hpos := zero_lt_one.trans_le (logScale_ge_one ell (F.stage j).minimum)
    rw [← mul_div_assoc,one_div,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (ho j) (by positivity)
  exact ⟨{
    stage := F.stage
    inner := F.inner
    source := v
    sourceSupport := hs
    supportInside := hi
    sourceSign := fun _ => hn
    sourceUnit := hu
    shape := F.shape
    minimumPos := F.minimumPos
    grading := F.grading
    maximumTendsToZero := F.maximumTendsToZero
    logConstant := F.logConstant
    logConstant_pos := F.logConstant_pos
    linearLog := F.linearLog
    growth := fun j hj => hg j (F.growth j hj)
    energy := fun h j hj => he j (F.energy h j hj)
    allLogPowers := hlog },rfl,rfl,id,id,ho⟩

end Buffer
end RitzPk.PositiveTests
