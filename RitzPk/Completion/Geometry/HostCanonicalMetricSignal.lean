import RitzPk.Completion.Geometry.HostPairingPerturbation

/-!
# The actual canonical signal survives a small L2 metric error

This is a consumer of the geometric low-branch metric estimate. It
retains the given CanonicalHostInput, including its exact w, z, actual
signal s and source scale h. The coefficient error is an L2 hypothesis
whose producer is separate; no sup-near-identity theorem is applied.

A tolerance is chosen before the domain, host, h, s, mesh, and canonical
input. The signal reserve is s0/4, hence at most s/4. The later physical
chart transport, subdivision, source smoothing and free-probe reaction
are separate construction duties. This file does not prove H10 by itself.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal

variable {d k : ℕ} {Q : TopologicalSpace.Opens (E d)}
  {h s s₀ Cm Cz Cw Cr κ : ℝ}

theorem canonical_source_gradient_ae_le
    (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ) :
    ∀ᵐ x ∂volume.restrict (Q : Set (E d)),
      ‖H01_gradient Q (H01_test Q I.w) x‖≤Cw/h := by
  have hb := enorm_ae_le_eLpNormEssSup
    (H01_gradient Q (H01_test Q I.w) : E d → E d)
    (volume.restrict (Q : Set (E d)))
  rw [← eLpNorm_exponent_top] at hb
  filter_upwards [hb] with x hx
  have hx' : ‖H01_gradient Q (H01_test Q I.w) x‖≤
      (eLpNorm (H01_gradient Q (H01_test Q I.w) : E d → E d) ∞
        (volume.restrict (Q : Set (E d)))).toReal := by
    simpa only [toReal_enorm] using
      (ENNReal.toReal_le_toReal enorm_ne_top I.gradientFinite).mpr hx
  exact hx'.trans I.sourceGradient

/-- The actual weighted canonical signal and its explicit integrability.
The only error premise is the genuine restricted L2 coefficient norm. -/
theorem canonical_metric_signal_of_error
    (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ)
    (B : E d → E d →L[ℝ] E d)
    (hB : MemLp (fun x => B x-ContinuousLinearMap.id ℝ (E d)) 2
      (volume.restrict (Q : Set (E d))))
    {δ : ℝ} (hδ : 0≤δ)
    (herror : ‖hB.toLp (fun x => B x-ContinuousLinearMap.id ℝ (E d))‖≤δ*h)
    (hbudget : δ*Cw*Cz≤s₀/4) :
    IntegrableOn (fun x => inner ℝ (B x (H01_gradient Q (H01_test Q I.w) x))
      (H01_gradient Q I.z x)) (Q : Set (E d)) volume ∧
      3*s/4≤∫ x in (Q : Set (E d)),
        inner ℝ (B x (H01_gradient Q (H01_test Q I.w) x)) (H01_gradient Q I.z x) := by
  have hM : 0≤Cw/h := ENNReal.toReal_nonneg.trans I.sourceGradient
  obtain ⟨hi,he⟩ := h01_weighted_pair_error_le B hB (H01_test Q I.w) I.z hM
    (canonical_source_gradient_ae_le I)
  have herrBound : (Cw/h)*‖hB.toLp
      (fun x => B x-ContinuousLinearMap.id ℝ (E d))‖*‖H01_gradient Q I.z‖≤s₀/4 := by
    calc
      _ ≤ (Cw/h)*(δ*h)*‖H01_gradient Q I.z‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herror hM) (norm_nonneg _)
      _ ≤ (Cw/h)*(δ*h)*Cz := mul_le_mul_of_nonneg_left I.dualEnergy
        (mul_nonneg hM (mul_nonneg hδ I.hPos.le))
      _ = δ*Cw*Cz := by field_simp [I.hPos.ne'] <;> ring
      _ ≤ s₀/4 := hbudget
  have he' := he.trans herrBound
  rw [I.actualSignal] at he'
  have hlo := (abs_le.mp he').1
  refine ⟨hi,?_⟩
  nlinarith [I.signalLower]

/-- Uniform tolerance selection. Its quantifier precedes even the
canonical domain, so it cannot conceal dependence on the actual host or
the arbitrarily small input scale. -/
theorem exists_canonical_metric_tolerance (s₀ Cw Cz : ℝ)
    (hs₀ : 0<s₀) (hCw : 0≤Cw) (hCz : 0≤Cz) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (d k : ℕ) (Q : TopologicalSpace.Opens (E d))
      (h s Cm Cr κ : ℝ) (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ)
      (B : E d → E d →L[ℝ] E d)
      (hB : MemLp (fun x => B x-ContinuousLinearMap.id ℝ (E d)) 2
        (volume.restrict (Q : Set (E d)))),
      ‖hB.toLp (fun x => B x-ContinuousLinearMap.id ℝ (E d))‖≤δ*h →
      IntegrableOn (fun x => inner ℝ (B x (H01_gradient Q (H01_test Q I.w) x))
        (H01_gradient Q I.z x)) (Q : Set (E d)) volume ∧
      3*s/4≤∫ x in (Q : Set (E d)),
        inner ℝ (B x (H01_gradient Q (H01_test Q I.w) x)) (H01_gradient Q I.z x) := by
  let δ : ℝ := s₀/(4*(Cw+1)*(Cz+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hbudget : δ*Cw*Cz≤s₀/4 := by
    have hprod : Cw*Cz≤(Cw+1)*(Cz+1) := by nlinarith
    calc
      δ*Cw*Cz=δ*(Cw*Cz) := by ring
      _≤δ*((Cw+1)*(Cz+1)) := mul_le_mul_of_nonneg_left hprod hδ.le
      _=s₀/4 := by
        dsimp [δ]
        field_simp [show Cw+1≠0 by positivity,show Cz+1≠0 by positivity]
        <;> ring
  refine ⟨δ,hδ,?_⟩
  intro d k Q h s Cm Cr κ I B hB herror
  exact canonical_metric_signal_of_error I B hB hδ.le herror hbudget

end RitzPk.Completion.Geometry.Host
