import RitzPk.Completion.Core.SectionIndependence

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Distributions

namespace EnclosedSeed
variable {d k : ℕ} (S : EnclosedSeed d k) (hk : 0 < k)

/-- The canonical H10 input family carries the literal doubled depth,
the same actual signal and complete free reaction.  Positive source
information is retained in addition to the signed H10 input record. -/
structure CanonicalInputs (degreePositive : 0 < k) where
  (intercept slope : ℕ)
  intercept_pos : 1 ≤ intercept
  slope_pos : 1 ≤ slope
  (ratio minimum shape sourceGradient dualEnergy reaction signal growth : ℝ)
  ratio_pos : 0 < ratio
  ratio_lt_one : ratio < 1
  minimum_pos : 0 < minimum
  shape_pos : 0 < shape
  sourceGradient_pos : 0 < sourceGradient
  dualEnergy_pos : 0 < dualEnergy
  reaction_pos : 0 < reaction
  signal_pos : 0 < signal
  growth_gt_one : 1 < growth
  input : ∀ J : ℕ, CanonicalHostInput S.geometry.outer k
    (ratio^(2*(intercept+slope*J))) (signal*growth^J) (signal*growth^J)
    minimum dualEnergy sourceGradient reaction shape
  positive : ∀ J x, 0 ≤ (input J).w x
  supported : ∀ J, tsupport ((input J).w : E d → ℝ) ⊆
    closure (S.geometry.parent : Set (E d))
  actualMesh : ∀ J, (input J).mesh = S.geometry.completedMesh (2*(intercept+slope*J))

/-- Construct the same canonical H10 data from the actual normalized
observation of the SAME expanding pair. The premise is a complete physical
observation, not a new certificate asserting the desired instability.
Positive source, complete free reaction, literal mesh and doubled depth
are retained by the inherited consumer below. -/
theorem canonicalInputs_of_observed_pair (hd : 2 ≤ d)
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
    Nonempty (S.CanonicalInputs hk) := by
  obtain ⟨i0, hi0⟩ := S.frozen.normalized
  obtain ⟨b, D0, τ, cm, κ, Cw, hb, hD0, hτ, hτ1, hcm, hκ, hCw, hI⟩ :=
    S.geometry.canonicalHostInputs_of_observed_pair S.traceGeometry k hk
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
        I.mesh = S.geometry.completedMesh (2*(D0+b*J)) := by
    intro J
    have h := hI J
    unfold a
    rw [div_mul_eq_mul_div]
    exact h
  choose I hpos hsupp hmesh using hI'
  exact ⟨{
    intercept := D0, slope := b, intercept_pos := hD0, slope_pos := hb
    ratio := τ, minimum := cm, shape := κ, sourceGradient := Cw
    dualEnergy := S.geometry.canonicalPairOwnRadius S.traceGeometry k hk p.x p.y
    reaction := S.geometry.canonicalPairFreeRadius S.traceGeometry k hk p.x p.y
    signal := a, growth := p.gain, ratio_pos := hτ, ratio_lt_one := hτ1
    minimum_pos := hcm, shape_pos := hκ, sourceGradient_pos := hCw
    dualEnergy_pos := S.geometry.canonicalPairOwnRadius_pos S.traceGeometry k hk p.x p.y
    reaction_pos := S.geometry.canonicalPairFreeRadius_pos S.traceGeometry k hk p.x p.y
    signal_pos := ha, growth_gt_one := p.gain_gt_one
    input := I, positive := hpos, supported := hsupp, actualMesh := hmesh }⟩

end EnclosedSeed
end RitzPk.Completion
