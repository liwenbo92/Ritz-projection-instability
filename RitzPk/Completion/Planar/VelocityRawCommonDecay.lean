import RitzPk.Completion.Planar.NormalizedBareEnergy
import RitzPk.Completion.Planar.VelocityMovingLimits
import RitzPk.Completion.Planar.VelocityLegalLimit

/-!
# Raw common-control decay for arbitrary varying full fields

The actual finite residual retains both nonnegative child loads.
Its exact expansion controls bare energy by residual minus the moving
mixed cap pairing. The characteristic collar minimum controls its
full raw mismatch with the original eta/u factor. A bounded leading
energy therefore forces the true raw common scalar to zero on every
root-fibre sequence, independently of whether its fields minimize.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

namespace PhysicalModel
variable (R : PhysicalModel alpha p) (hk : 0 < k)

/-- Exact residual on every original full field, with the actual
receiver load and the quadratic central load still present. -/
theorem finiteResidual_full_expansion (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k) :
    R.finiteResidual hk x U=R.normalizedBareEnergy hk U+
      2*R.normalizedCap hk x (R.normalizedCentralVelocity hk x U)+
      p.epsilon*R.normalizedCap hk (R.normalizedCentralVelocity hk x U)
        (R.normalizedCentralVelocity hk x U)+
      R.normalizedCap hk (R.normalizedReceiverTrace hk U) (R.normalizedReceiverTrace hk U)/p.epsilon := by
  let v := R.normalizedCentralVelocity hk x U
  let z := R.normalizedTrace hk ((R.response k hk).child (R.childIndex 0) U)
  let y := R.normalizedReceiverTrace hk U
  have hfirst : R.finiteResidual hk x U=R.normalizedBareEnergy hk U+
      (R.normalizedCap hk z z-R.normalizedCap hk x x+R.normalizedCap hk y y)/p.epsilon := by
    dsimp [z,y,normalizedReceiverTrace,finiteResidual,normalizedBareEnergy]
    rw [R.loaded_two_child_split hk,R.normalizedCap_normalizedTrace,
      R.normalizedCap_normalizedTrace,R.normalizedCap_apply]
    field_simp [R.positive.epsilon_pos.ne'] <;> ring
  rw [hfirst]
  have hz : z=x+p.epsilon • v := R.normalizedCentralTrace_update hk x U
  rw [hz,action_expand _ (R.normalizedCap_symmetric hk)]
  change R.normalizedBareEnergy hk U+
    ((R.normalizedCap hk x x+2*p.epsilon*R.normalizedCap hk x v+
      p.epsilon^2*R.normalizedCap hk v v)-R.normalizedCap hk x x+R.normalizedCap hk y y)/p.epsilon=_
  field_simp [R.positive.epsilon_pos.ne'] <;> ring

theorem normalizedBareEnergy_le_residual_mixed (x : PlanarState k alpha)
    (U : R.geometry.Gauge R.traceGeometry k) :
    R.normalizedBareEnergy hk U ≤ R.finiteResidual hk x U-
      2*R.normalizedCap hk x (R.normalizedCentralVelocity hk x U) := by
  rw [R.finiteResidual_full_expansion hk x U]
  have hcentral := mul_nonneg R.positive.epsilon_pos.le
    (R.normalizedCap_nonnegative hk (R.normalizedCentralVelocity hk x U))
  have hreceiver := div_nonneg (R.normalizedCap_nonnegative hk (R.normalizedReceiverTrace hk U))
    R.positive.epsilon_pos.le
  linarith

/-- The exact F-height, now charged to the sum of collar minima
rather than to a trial field or an assumed control limit. -/
theorem retainedMismatch_F_normalized_penalty (U : R.geometry.Gauge R.traceGeometry k) :
    stripPair k (R.retainedCollarMismatch hk U 0) (R.retainedCollarMismatch hk U 0) ≤
      (1-alpha)*(p.eta/p.u)*R.normalizedLeadingMinimum hk U := by
  let H := physicalEdgeHeight alpha p.u p.eta 0
  let S := stripPair k (R.retainedCollarMismatch hk U 0) (R.retainedCollarMismatch hk U 0)
  have hH : 0 < H := physicalEdgeHeight_positive R.positive 0
  have hsum : R.retainedCollarMinimum hk U 0 ≤ ∑ e : Fin 4, R.retainedCollarMinimum hk U e :=
    Finset.single_le_sum (fun e he => R.retainedCollarMinimum_nonnegative hk U e) (Finset.mem_univ 0)
  have hscaled := mul_le_mul_of_nonneg_left
    ((R.retainedMismatch_weighted_le_minimum hk U 0).trans hsum) R.positive.u_pos.le
  have hweighted : (p.u/H)*S ≤ R.normalizedLeadingMinimum hk U := by
    simpa only [normalizedLeadingMinimum,retainedCollarMinimum,div_eq_mul_inv,mul_assoc] using hscaled
  calc
    S = (H/p.u)*((p.u/H)*S) := by
      field_simp [hH.ne',R.positive.u_pos.ne'] <;> ring
    _ ≤ (H/p.u)*R.normalizedLeadingMinimum hk U :=
      mul_le_mul_of_nonneg_left hweighted (div_nonneg hH.le R.positive.u_pos.le)
    _ = _ := by
      dsimp [H]
      rw [physicalEdgeHeight_formula R.positive]
      change ((1-alpha)*p.eta/p.u)*R.normalizedLeadingMinimum hk U=_
      ring

end PhysicalModel

/-- Bounded actual leading minima force raw c→0 for every full
root-fibre sequence, including the arbitrary competitors in lower. -/
theorem normalizedRawCommonVelocity_tendsto_zero (hk : 0 < k)
    (Q : PhysicalSequence alpha) (x : PlanarState k alpha)
    (U : ∀ j, (Q.model j).geometry.Gauge (Q.model j).traceGeometry k)
    (hroot : ∀ j, ((Q.model j).response k hk).root (U j)=(Q.model j).normalizedRoot hk x)
    (D : ℝ) (hD : 0 ≤ D)
    (hleading : ∀ᶠ j in atTop, (Q.model j).normalizedLeadingMinimum hk (U j) ≤ D) :
    Tendsto (fun j => (Q.model j).normalizedRawCommonVelocity hk (U j)) atTop (𝓝 0) := by
  letI := totalDegreeSpace_finiteDimensional 1 k
  let m : ℕ → totalDegreeSpace 1 k := fun j => (Q.model j).retainedCollarMismatch hk (U j) 0
  let S : ℕ → ℝ := fun j => stripPair k (m j) (m j)
  have ha : 0 < 1-alpha := by linarith [(Q.model 0).positive.alpha_lt]
  have hupper : ∀ᶠ j in atTop, S j ≤ (1-alpha)*((Q.parameters j).eta/(Q.parameters j).u)*D := by
    filter_upwards [hleading] with j hj
    exact ((Q.model j).retainedMismatch_F_normalized_penalty hk (U j)).trans
      (mul_le_mul_of_nonneg_left hj (mul_nonneg ha.le
        (div_nonneg (Q.model j).positive.eta_pos.le (Q.model j).positive.u_pos.le)))
  have hscale : Tendsto (fun j => (1-alpha)*((Q.parameters j).eta/(Q.parameters j).u)*D)
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (Q.eta_over_u_zero.const_mul (1-alpha)).mul_const D
  have hS : Tendsto S atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale
      (Eventually.of_forall (fun j => stripPair_nonneg hk (m j))) hupper
  have hpos : actionPositive (stripAction k) := by
    intro f hf
    simpa only [stripAction_apply] using stripPair_positive hk f hf
  let C := positiveFunctionalRadius (stripAction k) hpos (lineEval k alpha)
  have heval (j : ℕ) : |lineValue (m j) alpha| ≤ C*Real.sqrt (S j) := by
    simpa only [stripAction_apply] using!
      positiveFunctional_bound (stripAction k) hpos (stripAction_symmetric k)
        (lineEval k alpha) (m j)
  have hsqrt : Tendsto (fun j => C*Real.sqrt (S j)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero,Function.comp_def] using!
      (Real.continuous_sqrt.continuousAt.tendsto.comp hS).const_mul C
  have hvalue : Tendsto (fun j => lineValue (m j) alpha) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [neg_zero] using hsqrt.neg) hsqrt
      (fun j => (abs_le.mp (heval j)).1) (fun j => (abs_le.mp (heval j)).2)
  have hidentity (j : ℕ) : (Q.model j).normalizedRawCommonVelocity hk (U j)=
      lineValue (m j) alpha+(1-alpha)*(Q.parameters j).eta*lineValue (lineDerivative x.1.val) alpha := by
    rw [(Q.model j).normalizedRawCommonVelocity_eq_characteristic_anchor hk x (U j) (hroot j),
      (Q.model j).characteristicMismatch_center_shift hk (U j),
      (Q.model j).retainedRootTrace_F_normalized hk x (U j) (hroot j)]
    rfl
  have hshift : Tendsto (fun j => (1-alpha)*(Q.parameters j).eta*lineValue (lineDerivative x.1.val) alpha)
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (Q.eta_zero.const_mul (1-alpha)).mul_const
      (lineValue (lineDerivative x.1.val) alpha)
  simpa only [hidentity,add_zero] using hvalue.add hshift

end RitzPk.Completion.Planar
