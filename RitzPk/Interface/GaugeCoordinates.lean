import RitzPk.Interface.TraceGauge

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
variable {d : ℕ} {ι : Type*} [Fintype ι]
variable (degree : ι → ℕ) (cells : ι → Set (E d)) (i₀ : ι) (x₀ : E d)

def restoreGauge (u : fieldGauge degree cells i₀ x₀) (c : ℝ) : matchedLocalPk degree cells :=
  u.val+constantMatched degree cells c

@[simp] theorem restoreGauge_evaluation (u : fieldGauge degree cells i₀ x₀) (c : ℝ) :
    matchedEvaluation degree cells i₀ x₀ (restoreGauge degree cells i₀ x₀ u c) = c := by
  change matchedEvaluation degree cells i₀ x₀ (u.val+constantMatched degree cells c) = c
  rw [map_add,u.property,matchedEvaluation_constant,zero_add]

@[simp] theorem gaugeSplit_restoreGauge (u : fieldGauge degree cells i₀ x₀) (c : ℝ) :
    gaugeSplit degree cells i₀ x₀ (restoreGauge degree cells i₀ x₀ u c) = u := by
  apply Subtype.ext
  change restoreGauge degree cells i₀ x₀ u c-
    constantMatched degree cells (matchedEvaluation degree cells i₀ x₀
      (restoreGauge degree cells i₀ x₀ u c)) = u.val
  rw [restoreGauge_evaluation]
  change u.val+constantMatched degree cells c-constantMatched degree cells c = u.val
  abel

@[simp] theorem gaugeSplit_coe (u : fieldGauge degree cells i₀ x₀) :
    gaugeSplit degree cells i₀ x₀ u.val = u := by
  have h := gaugeSplit_restoreGauge degree cells i₀ x₀ u 0
  simpa only [restoreGauge,map_zero,add_zero] using h

/-- Both directions are explicit on the complete matched field space. -/
def matchedGaugeEquiv : matchedLocalPk degree cells ≃ₗ[ℝ]
    ℝ × fieldGauge degree cells i₀ x₀ where
  toFun p := (matchedEvaluation degree cells i₀ x₀ p,gaugeSplit degree cells i₀ x₀ p)
  invFun q := restoreGauge degree cells i₀ x₀ q.2 q.1
  left_inv p := gauge_reconstruct degree cells i₀ x₀ p
  right_inv q := by
    apply Prod.ext
    · exact restoreGauge_evaluation degree cells i₀ x₀ q.2 q.1
    · exact gaugeSplit_restoreGauge degree cells i₀ x₀ q.2 q.1
  map_add' p q := by apply Prod.ext <;> exact map_add _ _ _
  map_smul' r p := by apply Prod.ext <;> exact map_smul _ _ _

@[simp] theorem matchedGaugeEquiv_apply (p : matchedLocalPk degree cells) :
    matchedGaugeEquiv degree cells i₀ x₀ p =
      (matchedEvaluation degree cells i₀ x₀ p,gaugeSplit degree cells i₀ x₀ p) := rfl

@[simp] theorem matchedGaugeEquiv_symm_apply (c : ℝ) (u : fieldGauge degree cells i₀ x₀) :
    (matchedGaugeEquiv degree cells i₀ x₀).symm (c,u) =
      u.val+constantMatched degree cells c := rfl

theorem restoreGauge_gradient (u : fieldGauge degree cells i₀ x₀) (c : ℝ)
    (i : ι) (x : E d) :
    gradient ((restoreGauge degree cells i₀ x₀ u c).val i).val x =
      gradient (u.val.val i).val x := by
  change gradient (fun y => (u.val.val i).val y+c) x = _
  have hp := (totalDegree_contDiff (u.val.val i).property).differentiable (by simp) x
  unfold gradient
  rw [(hp.hasFDerivAt.add_const c).fderiv]

theorem restoreGauge_energy (u v : fieldGauge degree cells i₀ x₀) (a b : ℝ) :
    matchedEnergy (restoreGauge degree cells i₀ x₀ u a)
      (restoreGauge degree cells i₀ x₀ v b) = matchedEnergy u.val v.val := by
  unfold matchedEnergy
  apply Finset.sum_congr rfl
  intro i hi
  apply integral_congr_ae
  filter_upwards [] with x
  rw [restoreGauge_gradient,restoreGauge_gradient]

/-- This is an equality of the actual cell-integrated mixed energies,
not merely equality of abstract coefficient norms. -/
theorem matchedEnergy_gaugeSplit (p q : matchedLocalPk degree cells) :
    matchedEnergy p q =
      matchedEnergy (gaugeSplit degree cells i₀ x₀ p).val
        (gaugeSplit degree cells i₀ x₀ q).val := by
  have hp : restoreGauge degree cells i₀ x₀ (gaugeSplit degree cells i₀ x₀ p)
      (matchedEvaluation degree cells i₀ x₀ p) = p :=
    gauge_reconstruct degree cells i₀ x₀ p
  have hq : restoreGauge degree cells i₀ x₀ (gaugeSplit degree cells i₀ x₀ q)
      (matchedEvaluation degree cells i₀ x₀ q) = q :=
    gauge_reconstruct degree cells i₀ x₀ q
  simpa only [hp,hq] using restoreGauge_energy degree cells i₀ x₀
    (gaugeSplit degree cells i₀ x₀ p) (gaugeSplit degree cells i₀ x₀ q)
    (matchedEvaluation degree cells i₀ x₀ p) (matchedEvaluation degree cells i₀ x₀ q)

end RitzPk
