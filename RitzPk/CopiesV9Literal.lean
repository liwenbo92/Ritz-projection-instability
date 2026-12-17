import RitzPk.CopiesV9Inputs
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace RitzPk.Completion.EnclosedSeed
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Distributions
variable {d k : ℕ} (S : EnclosedSeed d k) (hk : 0 < k)
theorem literal_inputs (hd : 2 ≤ d)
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
    (∀ i, S.frozen.β i = 1) → ∃ I : S.CanonicalInputs hk, ∀ J, (I.input J).w =
      profileTestLinear S.geometry.outer (S.geometry.wordProfile φ J) (wordWeight (fun _ => 1)) := by
  intro hβ
  obtain ⟨i0, _⟩ := S.frozen.normalized
  obtain ⟨b, D0, τ, cm, κ, Cw, hb, hD0, hτ, hτ1, hcm, hκ, hCw, hI⟩ :=
    S.geometry.all_inputs S.traceGeometry k hk
      S.capConnected S.outerConvex S.outerActual
      (S.canonicalFrame hk).stationaryResponse hd S.frozen.β hβ
      i0 p φ hφ hmax hsupport hobs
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
        I.w = profileTestLinear S.geometry.outer (S.geometry.wordProfile φ J) (wordWeight S.frozen.β) := by
    intro J
    have h := hI J
    unfold a
    rw [div_mul_eq_mul_div]
    exact h
  choose I hpos hsupp hmesh hall using hI'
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
    input := I, positive := hpos, supported := hsupp, actualMesh := hmesh },fun J => (hall J).trans (by rw [show S.frozen.β = fun _ => 1 from funext hβ])⟩

end RitzPk.Completion.EnclosedSeed
