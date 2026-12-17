import RitzPk.Completion.Core.PersistentFixedData
import RitzPk.Completion.Core.AffineSelection

/-!
# Persistent fixed-family scale budgets

The retained P1 scale selection and existing all-degree linear clock are
used directly. No new logarithmic selection argument or reindexing of the
source generation is introduced. Creation-time factors are combined once;
a per-step shape or scale loss is not iterated.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter
open scoped Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- One actual refinement clock after a grading pair is supplied. The
start is at least one so the first actual sibling host is available. -/
structure Clock (C : Constants Ω) (Λ ν : ℝ) (start : ℕ) where
  (admissibleStart offset slope : ℕ)
  requestedStart : max start 1≤admissibleStart
  offset_ready : admissibleStart≤offset
  slope_ge_two : 2≤slope
  small : C.b*dyadic admissibleStart≤1/2
  threshold : ∀J,selectedScale C.a C.b C.rho Λ ν admissibleStart J≤linearLevel offset slope J
  energyBudget : ∀J,dyadic (linearLevel offset slope J)*C.beta^J≤(1/4:ℝ)^J

namespace Clock
variable {C : Constants Ω} {Λ ν : ℝ} {start : ℕ} (W : Clock C Λ ν start)

def level : ℕ → ℕ := linearLevel W.offset W.slope

theorem level_ready (J : ℕ) : start≤W.level J :=
  (le_max_left _ _).trans (W.requestedStart.trans
    (W.offset_ready.trans (Nat.le_add_right _ _)))

theorem level_positive (J : ℕ) : 1≤W.level J :=
  (le_max_right _ _).trans (W.requestedStart.trans
    (W.offset_ready.trans (Nat.le_add_right _ _)))

theorem strictly_increasing : StrictMono W.level := by
  intro i j hij
  have hs : 0<W.slope := by have h := W.slope_ge_two; omega
  change W.offset+W.slope*i<W.offset+W.slope*j
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hij hs) _

theorem cofinal : Tendsto W.level atTop atTop :=
  linearLevel_tendsto W.offset W.slope (by have h := W.slope_ge_two; omega)

/-- Actual history diameter bounds, including every retained creation,
are the only mesh information consumed by the scale calculation. -/
theorem mesh_finish {R : FixedRealization Ω}
    (H : History R k C W.level) (ell : ℝ) (hell : 0<ell)
    (hΛ : 0<Λ) (hν : 1<ν) :
    ∃L : ℝ,0<L ∧
      (∀J,1≤J → 0<(H.mesh J).minDiameter ∧
        Λ*((H.mesh J).maxDiameter)^ν≤(H.mesh J).minDiameter ∧
        logScale ell (H.mesh J).minDiameter≤L*(1+(J:ℝ))) ∧
      Tendsto (fun J=>(H.mesh J).maxDiameter) atTop (𝓝 0) := by
  obtain ⟨L,hL,hstage,hfine⟩ := linearLevel_mesh_finish C.a_pos C.a_le_one
    C.b_pos C.rho_pos C.rho_lt_one hΛ hν W.admissibleStart W.offset W.slope
    W.offset_ready W.slope_ge_two W.small W.threshold
    (fun J=>(H.mesh J).minDiameter) (fun J=>(H.mesh J).maxDiameter)
    (fun J _=>⟨(H.mesh J).minDiameter_le_maxDiameter,H.minimum J,H.maximum J⟩)
  refine ⟨L+|Real.log ell|,add_pos_of_pos_of_nonneg hL (abs_nonneg _),?_,hfine⟩
  intro J hJ
  exact ⟨(hstage J hJ).1,(hstage J hJ).2.1,
    logScale_change_unit _ ell L J (hstage J hJ).1 hell (hstage J hJ).2.2⟩

/-- The actual physical exponent is retained in the history record.
Only at this d>=3 consumer is it bounded by one dyadic factor. -/
theorem energy_decay {R : FixedRealization Ω} (H : History R k C W.level)
    (hd3 : 3≤d) (J : ℕ) :
    ‖H01_gradient Ω (H01_test Ω (H.certificate J).input)‖≤C.energy*(1/2:ℝ)^J := by
  apply energy_norm_finish _ C.energy (norm_nonneg _) C.energy_nonneg J
  have hdy : dyadic (W.level J)≤1 := by
    unfold dyadic
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hp : (dyadic (W.level J))^(d-2)≤dyadic (W.level J) := by
    simpa only [pow_one] using pow_le_pow_of_le_one
      (dyadic_pos (W.level J)).le hdy (by omega : 1≤d-2)
  calc
    _≤C.energy^2*(dyadic (W.level J))^(d-2)*C.beta^J := H.energySquared J
    _≤C.energy^2*dyadic (W.level J)*C.beta^J :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
        (pow_nonneg C.beta_nonneg J)
    _=C.energy^2*(dyadic (W.level J)*C.beta^J) := by ring
    _≤C.energy^2*(1/4:ℝ)^J :=
      mul_le_mul_of_nonneg_left (W.energyBudget J) (sq_nonneg _)

end Clock

/-- The only new wrapper around the retained scalar lemmas packages the
actual initial level and strict monotonicity needed by persistence. -/
theorem clock_exists (C : Constants Ω) (Λ ν : ℝ) (hΛ : 0<Λ) (hν : 1<ν)
    (start : ℕ) : Nonempty (Clock C Λ ν start) := by
  obtain ⟨m,hm,hsmall⟩ := exists_admissible_start C.b (max start 1)
  obtain ⟨offset,slope,hoff,hslope,hthreshold,henergy⟩ := linearLevel_exists
    C.a_pos C.b_pos C.rho_pos C.rho_lt_one C.beta_nonneg hΛ hν m
  exact ⟨{
    admissibleStart:=m,offset:=offset,slope:=slope,
    requestedStart:=hm,offset_ready:=hoff,slope_ge_two:=hslope,small:=hsmall,
    threshold:=hthreshold,energyBudget:=henergy }⟩

/-- The one comparison at cell creation combines the full dyadic gap
with the original creation scale. No fresh factor is paid per stage. -/
theorem descendant_minimum_of_creation {a c rho hBirth hNow : ℝ}
    {birthLevel currentLevel birthStage currentStage : ℕ}
    (ha : 0≤a) (hc : 0≤c) (hrho : 0≤rho) (hrho1 : rho≤1)
    (hlevel : birthLevel≤currentLevel) (hstage : birthStage≤currentStage)
    (hbirth : a*dyadic birthLevel*rho^birthStage≤hBirth)
    (hdesc : c*dyadic (currentLevel-birthLevel)*hBirth≤hNow) :
    (c*a)*dyadic currentLevel*rho^currentStage≤hNow := by
  have hdy : dyadic (currentLevel-birthLevel)*dyadic birthLevel=dyadic currentLevel := by
    rw [dyadic,dyadic,dyadic,←pow_add,Nat.sub_add_cancel hlevel]
  have hr : rho^currentStage≤rho^birthStage := pow_le_pow_of_le_one hrho hrho1 hstage
  calc
    _≤(c*a)*dyadic currentLevel*rho^birthStage :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg (mul_nonneg hc ha) (dyadic_pos _).le)
    _=c*dyadic (currentLevel-birthLevel)*(a*dyadic birthLevel*rho^birthStage) := by
      rw [←hdy]
      ring
    _≤c*dyadic (currentLevel-birthLevel)*hBirth :=
      mul_le_mul_of_nonneg_left hbirth (mul_nonneg hc (dyadic_pos _).le)
    _≤hNow := hdesc

end RitzPk.Completion.PersistentFixed
