import RitzPk.Completion.Planar.UnforcedTrajectoryAdapters
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Polynomial Filter
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha mu : ℝ}

def ScalarExpEnvelope (mu : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s, 0 ≤ s → |f s| ≤ C*RitzPk.Strip.decMode mu s

namespace ScalarExpEnvelope

theorem zero (mu : ℝ) : ScalarExpEnvelope mu (fun _ => 0) :=
  ⟨0,le_rfl,by intro s hs; simp⟩

theorem decMode (a : ℝ) (ha : mu ≤ a) : ScalarExpEnvelope mu (RitzPk.Strip.decMode a) := by
  refine ⟨1,by norm_num,?_⟩
  intro s hs
  rw [one_mul,abs_of_pos (show 0 < RitzPk.Strip.decMode a s from Real.exp_pos _)]
  exact RitzPk.Strip.decMode_le a mu s ha hs

theorem const_mul {f : ℝ → ℝ} (hf : ScalarExpEnvelope mu f) (a : ℝ) :
    ScalarExpEnvelope mu (fun s => a*f s) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨|a| *C,mul_nonneg (abs_nonneg _) hC,?_⟩
  intro s hs
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf s hs) (abs_nonneg _)

theorem add {f g : ℝ → ℝ} (hf : ScalarExpEnvelope mu f) (hg : ScalarExpEnvelope mu g) :
    ScalarExpEnvelope mu (fun s => f s+g s) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro s hs
  calc
    _ ≤ |f s|+|g s| := abs_add_le _ _
    _ ≤ C*RitzPk.Strip.decMode mu s+D*RitzPk.Strip.decMode mu s :=
      add_le_add (hf s hs) (hg s hs)
    _ = _ := by ring

theorem sub {f g : ℝ → ℝ} (hf : ScalarExpEnvelope mu f) (hg : ScalarExpEnvelope mu g) :
    ScalarExpEnvelope mu (fun s => f s-g s) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro s hs
  calc
    _ ≤ |f s|+|g s| := abs_sub _ _
    _ ≤ C*RitzPk.Strip.decMode mu s+D*RitzPk.Strip.decMode mu s :=
      add_le_add (hf s hs) (hg s hs)
    _ = _ := by ring

theorem product_integrable {f g : ℝ → ℝ} (hf : ScalarExpEnvelope mu f)
    (hg : ScalarExpEnvelope mu g) (hmu : 0 < mu)
    (hfc : Continuous f) (hgc : Continuous g) :
    IntegrableOn (fun s => f s*g s) (Ici (0:ℝ)) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  have hint : IntegrableOn (fun s : ℝ => (C*D)*Real.exp (-2*mu*s)) (Ici (0:ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (show -2*mu < 0 by linarith) (0:ℝ)).const_mul (C*D)
  apply hint.mono' (hfc.mul hgc).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  calc
    _ ≤ (C*RitzPk.Strip.decMode mu s)*(D*RitzPk.Strip.decMode mu s) :=
      mul_le_mul (hf s hs) (hg s hs) (abs_nonneg _)
        (mul_nonneg hC (Real.exp_pos _).le)
    _ = (C*D)*(Real.exp (-mu*s)*Real.exp (-mu*s)) := by
      unfold RitzPk.Strip.decMode
      ring
    _ = (C*D)*Real.exp ((-mu*s)+(-mu*s)) := by rw [Real.exp_add]
    _ = _ := by congr 2; ring

end ScalarExpEnvelope

theorem qFactorPath_coefficient_envelope (mu : ℝ) (hmu : mu < 1)
    (p0 : Polynomial ℝ) (j : ℕ) :
    ScalarExpEnvelope mu (fun s => (RitzPk.Strip.qFactorPath k mu p0 s).coeff j) := by
  by_cases hj : j < k
  · simpa only [ScalarExpEnvelope,RitzPk.Strip.qFactorPath,RitzPk.Strip.finitePoly_coeff,
      if_pos hj] using RitzPk.Strip.qFactorCoeff_envelope k mu hmu p0 j
  · simpa only [RitzPk.Strip.qFactorPath,RitzPk.Strip.finitePoly_coeff,if_neg hj]
      using ScalarExpEnvelope.zero mu

theorem commonPath_coefficient_envelope (theta mu : ℝ) (hmu : mu < 1)
    (p0 c0 : Polynomial ℝ) (j : ℕ) :
    ScalarExpEnvelope mu (fun s => (RitzPk.Strip.commonPath k theta mu p0 c0 s).coeff j) := by
  by_cases hj : j < k+1
  · simpa only [ScalarExpEnvelope,RitzPk.Strip.commonPath,RitzPk.Strip.finitePoly_coeff,
      if_pos hj] using RitzPk.Strip.commonCoeff_envelope k theta mu hmu p0 c0 j
  · simpa only [RitzPk.Strip.commonPath,RitzPk.Strip.finitePoly_coeff,if_neg hj]
      using ScalarExpEnvelope.zero mu

theorem unforcedControl_coefficient_envelope (theta mu : ℝ) (hmu : mu < 1)
    (p0 : Polynomial ℝ) (j : ℕ) :
    ScalarExpEnvelope mu (fun s => (RitzPk.Strip.unforcedControl k theta mu p0 s).coeff j) := by
  have hj : mu ≤ (j+1:ℝ) := by have h := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
  simpa only [RitzPk.Strip.unforcedControl_coeff_modes] using
    ((ScalarExpEnvelope.decMode mu le_rfl).const_mul
      (RitzPk.Strip.controlSlow k theta mu p0 j)).add
      ((ScalarExpEnvelope.decMode (j+1:ℝ) hj).const_mul
        (RitzPk.Strip.controlFast k theta mu p0 j))

theorem qFactorVel_coefficient_envelope (mu : ℝ) (hmu : mu < 1)
    (p0 : Polynomial ℝ) (j : ℕ) :
    ScalarExpEnvelope mu (fun s => (RitzPk.Strip.qFactorVel k mu p0 s).coeff j) := by
  have h := ((ScalarExpEnvelope.decMode mu le_rfl).const_mul
    ((1-mu)*p0.eval 0*(RitzPk.Strip.profileFactor k).coeff j)).sub
    ((qFactorPath_coefficient_envelope (k := k) mu hmu p0 j).const_mul (j+1:ℝ))
  simpa only [RitzPk.Strip.qFactorVel_coeff,RitzPk.Strip.endpointPath,
    mul_assoc,mul_comm,mul_left_comm] using h

theorem commonVel_coefficient_envelope (theta mu : ℝ) (hmu : mu < 1)
    (p0 c0 : Polynomial ℝ) (j : ℕ) :
    ScalarExpEnvelope mu (fun s => (RitzPk.Strip.commonVel k theta mu p0 c0 s).coeff j) := by
  simpa only [RitzPk.Strip.commonVel_coeff] using
    (unforcedControl_coefficient_envelope (k := k) theta mu hmu p0 j).sub
      ((commonPath_coefficient_envelope (k := k) theta mu hmu p0 c0 j).const_mul (j:ℝ))

theorem anchored_coefficient_envelope (p : ℝ → Polynomial ℝ)
    (h : ∀ j, ScalarExpEnvelope mu (fun s => (p s).coeff j)) (j : ℕ) :
    ScalarExpEnvelope mu (fun s => (RitzPk.Strip.anchored (p s)).coeff j) := by
  cases j with
  | zero => simpa only [anchored_coefficient_zero] using h 0
  | succ j => simpa only [anchored_coefficient_succ] using (h (j+1)).sub (h j)

theorem decMode_square (mu s : ℝ) :
    (RitzPk.Strip.decMode mu s)^2 = Real.exp (-2*mu*s) := by
  rw [pow_two,RitzPk.Strip.decMode,← Real.exp_add]
  congr 1
  ring

/-- The exact semantic coefficient square, with all permitted modes,
has a finite bound obtained from the explicit scalar mode bounds. -/
theorem lineOfPolynomial_square_envelope (p : ℝ → Polynomial ℝ)
    (hp : ∀ s, (p s).natDegree ≤ k)
    (h : ∀ j, ScalarExpEnvelope mu (fun s => (p s).coeff j)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ s, 0 ≤ s →
      coefficientSq (lineOfPolynomial (p s) (hp s)) ≤ D*Real.exp (-2*mu*s) := by
  classical
  choose C hC hbound using (fun a : Exponent 1 k => h (exponent a 0))
  refine ⟨∑ a : Exponent 1 k, (C a)^2,
    Finset.sum_nonneg (fun a ha => sq_nonneg _),?_⟩
  intro s hs
  unfold coefficientSq
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  rw [lineOfPolynomial_coefficient]
  have hb := (sq_le_sq₀ (abs_nonneg ((p s).coeff (exponent a 0)))
    (mul_nonneg (hC a) (show 0 ≤ RitzPk.Strip.decMode mu s from (Real.exp_pos _).le))).mpr (hbound a s hs)
  simpa only [sq_abs,mul_pow,decMode_square] using hb

/-- Integrate an actual bilinear action using its complete finite
coefficient expansion.  Different paths and different coefficient
constants are permitted; only the positive decay rate is shared. -/
theorem stateAction_integrable_of_scalar_envelopes
    (A : RealAction (PlanarState k alpha)) (x y : ℝ → PlanarState k alpha)
    (hmu : 0 < mu)
    (hxc : ∀ block a, Continuous (fun s => stateCoefficient (x s) block a))
    (hyc : ∀ block a, Continuous (fun s => stateCoefficient (y s) block a))
    (hx : ∀ block a, ScalarExpEnvelope mu (fun s => stateCoefficient (x s) block a))
    (hy : ∀ block a, ScalarExpEnvelope mu (fun s => stateCoefficient (y s) block a)) :
    IntegrableOn (fun s => A (x s) (y s)) (Ici (0:ℝ)) := by
  have hterm (i j : StateCoefficientIndex k) :=
    ((hx i.1 i.2).product_integrable (hy j.1 j.2) hmu
      (hxc i.1 i.2) (hyc j.1 j.2)).mul_const
      (A (stateCoefficientGenerator k alpha i) (stateCoefficientGenerator k alpha j))
  have hsum := integrable_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ => hterm i j))
  simpa only [← stateAction_expand] using! hsum

theorem fullPairAction_integrable_of_scalar_envelopes
    (A : RealAction (FullPair k alpha)) (x v : ℝ → PlanarState k alpha)
    (hmu : 0 < mu)
    (hxc : ∀ block a, Continuous (fun s => stateCoefficient (x s) block a))
    (hvc : ∀ block a, Continuous (fun s => stateCoefficient (v s) block a))
    (hx : ∀ block a, ScalarExpEnvelope mu (fun s => stateCoefficient (x s) block a))
    (hv : ∀ block a, ScalarExpEnvelope mu (fun s => stateCoefficient (v s) block a)) :
    IntegrableOn (fun s => A (x s,v s) (x s,v s)) (Ici (0:ℝ)) := by
  have hll := stateAction_integrable_of_scalar_envelopes
    (pairStateAction A (statePairLeft k alpha) (statePairLeft k alpha)) x x hmu hxc hxc hx hx
  have hlr := stateAction_integrable_of_scalar_envelopes
    (pairStateAction A (statePairLeft k alpha) (statePairRight k alpha)) x v hmu hxc hvc hx hv
  have hrl := stateAction_integrable_of_scalar_envelopes
    (pairStateAction A (statePairRight k alpha) (statePairLeft k alpha)) v x hmu hvc hxc hv hx
  have hrr := stateAction_integrable_of_scalar_envelopes
    (pairStateAction A (statePairRight k alpha) (statePairRight k alpha)) v v hmu hvc hvc hv hv
  simp_rw [fullPairAction_split]
  exact ((hll.add hlr).add hrl).add hrr

end RitzPk.Completion.Planar
