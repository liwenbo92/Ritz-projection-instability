import RitzPk.PositivePair
import RitzPk.Completion.Core.PhysicalFamilies

/-!
# A positive test for the very same physical Ritz projection
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PositiveTests
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Completion
open scoped Classical ENNReal Topology Distributions

variable {d k : ℕ} {D U : TopologicalSpace.Opens (E d)} {δ : ℝ}

private theorem sup_sub (u v : H01 D) :
    physicalEssentialSup D (u-v) ≤ physicalEssentialSup D u + physicalEssentialSup D v := by
  unfold physicalEssentialSup
  rw [map_sub]
  refine le_trans (le_of_eq (eLpNorm_congr_ae
    ((Lp.coeFn_sub (H01_value D u) (H01_value D v)).filter_mono
      (ae_mono Measure.restrict_le_self)))) ?_
  exact eLpNorm_sub_le (Lp.aestronglyMeasurable _).restrict
    (Lp.aestronglyMeasurable _).restrict le_top

private theorem sup_smul (a : ℝ) (u : H01 D) :
    (physicalEssentialSup D (a • u)).toReal = |a| * (physicalEssentialSup D u).toReal := by
  unfold physicalEssentialSup
  rw [map_smul,eLpNorm_congr_ae ((Lp.coeFn_smul a (H01_value D u)).filter_mono
    (ae_mono Measure.restrict_le_self)),eLpNorm_const_smul,ENNReal.toReal_mul,
    toReal_enorm,Real.norm_eq_abs]

variable (T : PhysicalStage d k) (hd : 2 ≤ d)

theorem output_smul (a : ℝ) (u : TestFunction T.trial.D ℝ ⊤) :
    (T.output hd (a • u)).toReal = |a| * (T.output hd u).toReal := by
  change (physicalEssentialSup T.trial.D (T.trial.ritz hd
    (testInH01Linear T.trial.D (a • u)))).toReal = _
  rw [map_smul,map_smul,sup_smul]
  rfl

theorem select (w : TestFunction T.trial.D ℝ ⊤)
    (hU : tsupport (w : E d → ℝ) ⊆ (U : Set (E d)))
    (hw : ∀ x, |w x| ≤ 1) (hδ : 0 < δ) :
    ∃ v : TestFunction T.trial.D ℝ ⊤, Good w U δ v ∧
      (T.output hd w).toReal ≤ (T.output hd v).toReal := by
  obtain ⟨p,m,hp,hm,he⟩ := pair w hU hw hδ
  have hu : T.output hd (p-m) ≤ T.output hd p + T.output hd m := by
    change physicalEssentialSup T.trial.D (T.trial.ritz hd
      (testInH01Linear T.trial.D (p-m))) ≤ _
    rw [map_sub,map_sub]
    exact sup_sub _ _
  have hs := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨T.output_finite hd p,T.output_finite hd m⟩) hu
  rw [ENNReal.toReal_add (T.output_finite hd p) (T.output_finite hd m),he,output_smul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)] at hs
  rcases le_total (T.output hd p).toReal (T.output hd m).toReal with h|h
  · exact ⟨m,hm,by linarith⟩
  · exact ⟨p,hp,by linarith⟩

/-- No geometric constant and no ambient extension are used here. -/
theorem positive (w : TestFunction T.trial.D ℝ ⊤)
    (hU : tsupport (w : E d → ℝ) ⊆ (U : Set (E d)))
    (hw : T.sourceNorm w = 1) (hδ : 0 < δ) :
    ∃ v : TestFunction T.trial.D ℝ ⊤, tsupport (v : E d → ℝ) ⊆ (U : Set (E d)) ∧
      (∀ x, 0 ≤ v x) ∧ T.sourceNorm v = 1 ∧ energy v ≤ 3 * energy w + 2 * δ ∧
      (T.output hd w).toReal / 5 ≤ (T.output hd v).toReal := by
  obtain ⟨hb,σ,hσ,x,hx⟩ := Geometry.Host.smoothTest_unit_bounds_peak _ w hw
  have hx' := congrArg abs hx
  rw [abs_mul,hσ,one_mul,abs_one] at hx'
  obtain ⟨v,hv,hl⟩ := select T hd w hU hb hδ
  have hn (y) : 0 ≤ v y := (abs_nonneg _).trans (hv.bounds y).1
  have hxv : 1 ≤ v x := hx' ▸ (hv.bounds x).1
  have hne : v ≠ 0 := by
    intro hz
    rw [hz] at hxv
    change 1 ≤ (0:ℝ) at hxv
    norm_num at hxv
  obtain ⟨z,hz,hmax⟩ := nonnegative_test_attains_positive_maximum _ v hn hne
  have ha : 1 ≤ v z := hxv.trans (hmax x)
  have ha' : (v z)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have ha'' : 1/5 ≤ (v z)⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le hz (hv.bounds z).2
  have hnn (y) : 0 ≤ ((v z)⁻¹ • v : TestFunction T.trial.D ℝ ⊤) y :=
    mul_nonneg (inv_nonneg.mpr hz.le) (hn y)
  refine ⟨(v z)⁻¹ • v,?_,hnn,?_,?_,?_⟩
  · exact (tsupport_comp_subset (g := fun t : ℝ => (v z)⁻¹*t)
      (mul_zero _) _).trans hv.inside
  · apply smooth_unit_essential
    · intro y
      rw [abs_of_nonneg (hnn y)]
      change (v z)⁻¹*v y ≤ 1
      exact (inv_mul_le_iff₀ hz).mpr (by simpa using hmax y)
    · refine ⟨z,?_⟩
      rw [abs_of_nonneg (hnn z)]
      exact inv_mul_cancel₀ hz.ne'
  · rw [energy_smul,abs_of_pos (inv_pos.mpr hz)]
    exact (mul_le_of_le_one_left (show 0 ≤ energy v from norm_nonneg _) ha').trans hv.cost
  · rw [output_smul,abs_of_pos (inv_pos.mpr hz)]
    calc
      _ = 1/5 * (T.output hd w).toReal := by ring
      _ ≤ _ := mul_le_mul ha'' hl ENNReal.toReal_nonneg (by positivity)

end RitzPk.PositiveTests
