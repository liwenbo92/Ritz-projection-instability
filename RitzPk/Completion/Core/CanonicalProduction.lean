import RitzPk.Completion.Core.StationaryHarmonicExclusion
import RitzPk.Completion.Core.FrameHarmonicKernel
import RitzPk.Completion.Core.CanonicalInputs

/-! The detector and canonical certificate bridge uses the same actual
expanding pair, cap, collar and physical stationary response.  The complete smooth-test kernel is shared with the ordinary-tail branch.
Local flux transmission and actual facet paths remain named producers.
The filled-parent harmonic identity, complex directional maximum and
positive normalized same-pair detector consumers have written bodies.
The observation-to-certificate consumer is independently imported. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Distributions

namespace EnclosedSeed
variable {d k : ℕ} (S : EnclosedSeed d k) (hk : 0 < k)

/-- The SAME actual expanding pair has a normalized nonnegative frame
test. If every complete smooth test annihilated both lifts, the shared
full-frame kernel would give two global harmonic polynomials; their true
root/child equations and the frozen derivative gate contradict expansion.
No separately chosen eigenpair or detector subspace is substituted. -/
theorem stationary_pair_detector (hd : 2 ≤ d)
    (p : ExpandingPair
      (childSum ((S.canonicalFrame hk).transfer (S.canonicalFrame hk).stationaryResponse)
        (fun i => (S.canonicalFrame hk).weight i * S.frozen.β i))) :
    ∃ φ : TestFunction S.geometry.parent ℝ ⊤,
      tsupport (φ : E d → ℝ) ⊆ (S.geometry.frame : Set (E d)) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∃ x, φ x = 1) ∧
      0 < (S.geometry.frameObservation S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse φ p.x)^2 +
        (S.geometry.frameObservation S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse φ p.y)^2 := by
  classical
  by_contra hnone
  have hzero : ∀ φ : TestFunction S.geometry.frame ℝ ⊤,
      S.geometry.frameTestPairLinear S.traceGeometry k hk
        (S.canonicalFrame hk).stationaryResponse p.x p.y φ = 0 := by
    intro φ
    by_contra hφ
    exact hnone (S.geometry.normalized_frame_detector_of_observation
      S.traceGeometry k hk (S.canonicalFrame hk).stationaryResponse p.x p.y φ hφ)
  have hx : ∀ φ : TestFunction S.geometry.frame ℝ ⊤,
      smoothMatchedPair (φ : E d → ℝ)
        (S.geometry.stationaryFrameLinear S.traceGeometry k hk
          (S.canonicalFrame hk).stationaryResponse p.x) = 0 := by
    intro φ
    exact congrArg Prod.fst (hzero φ)
  have hy : ∀ φ : TestFunction S.geometry.frame ℝ ⊤,
      smoothMatchedPair (φ : E d → ℝ)
        (S.geometry.stationaryFrameLinear S.traceGeometry k hk
          (S.canonicalFrame hk).stationaryResponse p.y) = 0 := by
    intro φ
    exact congrArg Prod.snd (hzero φ)
  obtain ⟨P, hLapP, hP⟩ := frame_globalHarmonic_of_all_smooth_tests hd S.geometry
    (S.geometry.stationaryFrameLinear S.traceGeometry k hk
      (S.canonicalFrame hk).stationaryResponse p.x) hx
  obtain ⟨Q, hLapQ, hQ⟩ := frame_globalHarmonic_of_all_smooth_tests hd S.geometry
    (S.geometry.stationaryFrameLinear S.traceGeometry k hk
      (S.canonicalFrame hk).stationaryResponse p.y) hy
  exact S.stationary_expanding_pair_not_global_harmonic hk p hd P Q hLapP hLapQ hP hQ

/-- Produce an actual observation before invoking the independently
factored canonical consumer. This retains the original unconditional
enclosed-seed interface and its complete physical dependencies. -/
theorem canonicalInputs (hd : 2 ≤ d) : Nonempty (S.CanonicalInputs hk) := by
  obtain ⟨p⟩ := S.canonicalExpanding hk
  obtain ⟨φ, hsupport, hφ, hmax, hobs⟩ := S.stationary_pair_detector hk hd p
  exact S.canonicalInputs_of_observed_pair hk hd p φ hsupport hφ hmax hobs

end EnclosedSeed
end RitzPk.Completion
