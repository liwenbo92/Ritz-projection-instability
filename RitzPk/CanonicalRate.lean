import RitzPk.CanonicalRateGate
import RitzPk.CanonicalRateSource
import RitzPk.Completion.Core.CanonicalProduction

/-!
# The canonical inputs at their true source scale

The minimum contraction is attained by an actual child. The copied
source energy uses the square weights, while the frozen derivative
gate uses absolute weights. Thus the minimum contraction times the
source energy base is at most one. The stationary response gives
strict inequality for the squared gain of the same observed pair.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.EnclosedSeed
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Distributions

variable {d k : ℕ} (S : EnclosedSeed d k) (hk : 0 < k)

/-- The source is estimated at generation J even though the completed
mesh and calibrated dual use the deeper cap schedule. -/
structure SourceRate (K : S.CanonicalInputs hk) : Prop where
  minimum : (∃ i, K.ratio = (S.geometry.child i).ratio) ∧
    (∀ i, K.ratio ≤ (S.geometry.child i).ratio)
  lip : ∃ L : ℝ, 0 < L ∧ ∀ (J : ℕ) (x y : E d),
    |(K.input J).w x - (K.input J).w y| ≤ L * (K.ratio⁻¹)^J * dist x y
  gate : K.growth^2 < K.ratio⁻¹
  energy : ∃ L : ℝ, 0 < L ∧ ∀ J : ℕ,
    ‖H01_gradient S.geometry.outer (H01_test S.geometry.outer (K.input J).w)‖ ≤
      L * (S.geometry.copiedNormBase S.frozen.β)^J
  growth_energy : K.growth^2 < S.geometry.copiedEnergyBase S.frozen.β
  energy_gate : S.geometry.copiedEnergyBase S.frozen.β ≤ K.ratio⁻¹
  pointwise : ∀ (J : ℕ) (x : E d),
    ‖gradient ((K.input J).w : E d → ℝ) x‖ ≤ K.sourceGradient / K.ratio^J

/-- The derivative gate controls the energy base without a packing
argument or an extra dimension restriction. -/
theorem copiedEnergy_le_inv {τ : ℝ} (hτ : 0 < τ)
    (hmin : ∀ i, τ ≤ (S.geometry.child i).ratio) :
    S.geometry.copiedEnergyBase S.frozen.β ≤ τ⁻¹ := by
  rw [← one_div,le_div_iff₀ hτ,PhysicalFrameGeometry.copiedEnergyBase,Finset.sum_mul]
  apply le_trans _ S.frozen.derivativeGate
  apply Finset.sum_le_sum
  intro i hi
  have hs : (S.frozen.β i)^2 ≤ |S.frozen.β i| := by
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (S.frozen.bounded i)
  have hp := pow_nonneg (S.geometry.child i).ratioPos.le (d-2)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hs hp) (hmin i)
    hτ.le (mul_nonneg hp (abs_nonneg _))

/-- Uniform canonical data from a fixed physical, observed expanding
pair. Only the dual is adjusted by calibration. -/
theorem canonicalInputs_with_rate_of_observed_pair (hd : 2 ≤ d)
    (p : ExpandingPair
      (childSum ((S.canonicalFrame hk).transfer (S.canonicalFrame hk).stationaryResponse)
        (fun i => (S.canonicalFrame hk).weight i * S.frozen.β i)))
    (φ : TestFunction S.geometry.parent ℝ ⊤)
    (hsupport : tsupport (φ : E d → ℝ) ⊆ (S.geometry.frame : Set (E d)))
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hmax : ∃ x, φ x = 1)
    (hobs : 0 < (S.geometry.frameObservation S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse φ p.x)^2 +
      (S.geometry.frameObservation S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse φ p.y)^2) :
    ∃ K : S.CanonicalInputs hk, S.SourceRate hk K := by
  obtain ⟨i0, hi0⟩ := S.frozen.normalized
  obtain ⟨b, D0, τ, cm, κ, Cw, hb, hD0, hτ, hτ1, hcm, hκ, hCw, hmin, hratio, hI⟩ :=
    S.geometry.canonicalHostInputs_of_observed_pair_with_rate S.traceGeometry k hk
      S.capConnected S.outerConvex S.outerActual
      (S.canonicalFrame hk).stationaryResponse hd S.frozen.β S.frozen.bounded
      i0 hi0 p φ hφ hmax hsupport hobs
  let a := Real.sqrt
    ((S.geometry.frameObservation S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse φ p.x)^2 +
     (S.geometry.frameObservation S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse φ p.y)^2) / 12
  have ha : 0 < a := div_pos (Real.sqrt_pos.2 hobs) (by norm_num)
  have hI' : ∀ J : ℕ, ∃ I : CanonicalHostInput S.geometry.outer k
      (τ^(2*(D0+b*J))) (a*p.gain^J) (a*p.gain^J) cm
      (S.geometry.canonicalPairOwnRadius S.traceGeometry k hk p.x p.y) Cw
      (S.geometry.canonicalPairFreeRadius S.traceGeometry k hk p.x p.y) κ,
      (∀ x, 0 ≤ I.w x) ∧ tsupport (I.w : E d → ℝ) ⊆
        closure (S.geometry.parent : Set (E d)) ∧
        I.mesh = S.geometry.completedMesh (2*(D0+b*J)) ∧
        (∀ z, ‖gradient (I.w : E d → ℝ) z‖ ≤ Cw / τ^J) ∧
        ‖H01_gradient S.geometry.outer (H01_test S.geometry.outer I.w)‖ ≤
          ‖H01_gradient S.geometry.parent (H01_test S.geometry.parent φ)‖ *
            (S.geometry.copiedNormBase S.frozen.β)^J := by
    intro J
    have h := hI J
    unfold a
    rw [div_mul_eq_mul_div]
    exact h
  choose I hpos hsupp hmesh hgrad henergy using hI'
  let K : S.CanonicalInputs hk := {
    intercept := D0, slope := b, intercept_pos := hD0, slope_pos := hb
    ratio := τ, minimum := cm, shape := κ, sourceGradient := Cw
    dualEnergy := S.geometry.canonicalPairOwnRadius S.traceGeometry k hk p.x p.y
    reaction := S.geometry.canonicalPairFreeRadius S.traceGeometry k hk p.x p.y
    signal := a, growth := p.gain, ratio_pos := hτ, ratio_lt_one := hτ1
    minimum_pos := hcm, shape_pos := hκ, sourceGradient_pos := hCw
    dualEnergy_pos := S.geometry.canonicalPairOwnRadius_pos S.traceGeometry k hk p.x p.y
    reaction_pos := S.geometry.canonicalPairFreeRadius_pos S.traceGeometry k hk p.x p.y
    signal_pos := ha, growth_gt_one := p.gain_gt_one
    input := I, positive := hpos, supported := hsupp, actualMesh := hmesh }
  have hge : K.growth^2 < S.geometry.copiedEnergyBase S.frozen.β :=
    (S.canonicalFrame hk).gain_sq_lt_weighted_energy
      (S.canonicalFrame hk).stationaryResponse S.frozen.β p
  have he : S.geometry.copiedEnergyBase S.frozen.β ≤ K.ratio⁻¹ :=
    S.copiedEnergy_le_inv hτ hratio
  refine ⟨K,⟨⟨hmin,hratio⟩,⟨Cw,hCw,?_⟩,hge.trans_le he,?_,hge,he,hgrad⟩⟩
  · exact fun J => test_lip_of_generation_bound (I J).w Cw τ J (hgrad J)
  · let E₀ := ‖H01_gradient S.geometry.parent (H01_test S.geometry.parent φ)‖
    have hp : 0 ≤ E₀ := norm_nonneg _
    refine ⟨E₀+1,by positivity,?_⟩
    intro J
    exact (henergy J).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (pow_nonneg (Real.sqrt_nonneg _) _))

/-- Both the planar and higher-dimensional seeds provide the source
rate, using the same detector and the same expanding pair. -/
theorem canonicalInputs_with_rate_of_two_le (hd : 2 ≤ d) :
    ∃ K : S.CanonicalInputs hk, S.SourceRate hk K := by
  obtain ⟨p⟩ := S.canonicalExpanding hk
  obtain ⟨φ,hsupport,hφ,hmax,hobs⟩ := S.stationary_pair_detector hk hd p
  exact S.canonicalInputs_with_rate_of_observed_pair hk hd p φ hsupport hφ hmax hobs

/-- Higher-dimensional specialization for placement of a common input. -/
theorem canonicalInputs_with_rate (hd3 : 3 ≤ d) :
    ∃ K : S.CanonicalInputs hk, S.SourceRate hk K :=
  S.canonicalInputs_with_rate_of_two_le hk (by omega)

end RitzPk.Completion.EnclosedSeed
