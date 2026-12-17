import RitzPk.Certificates.PhysicalTreeProducer
import RitzPk.Certificates.WordFieldPairing
import RitzPk.Geometry.StationaryFrameRestriction

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Distributions

variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)
variable (S : (G.meshResponseFrame g k hk).FixedResponse)
variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

/-- Exact stationary mixed pairing at every generation strictly before
the terminal caps. The raw descendant constants are retained until the
smooth-test gradient identity removes them. -/
theorem stationaryH01_wordGeneration_pairing (hd : 2 ≤ d)
    (D J : ℕ) (hJD : J < D) (φ : TestFunction G.parent ℝ ⊤)
    (hframe : tsupport (φ : E d → ℝ) ⊆ (G.frame : Set (E d)))
    (β : Fin G.count → ℝ) (x : G.Trace g k) :
    H01_dirichlet G.outer
      (H01_test G.outer (profileTestLinear G.outer (G.wordProfile φ J) (wordWeight β)))
      (G.stationaryH01Linear g k hk hconn S hconv hactual D x) =
        G.frameObservation g k hk S φ
          (((childSum ((G.meshResponseFrame g k hk).transfer S)
            (fun i => (G.meshResponseFrame g k hk).weight i*β i))^J) x) := by
  let n := D-J-1
  have hD : n+J+1 = D := by dsimp [n]; omega
  rw [← hD]
  apply G.completedWordGeneration_pairing hconv hactual hd g k hk S (n+J+1) J
    φ hframe β x (G.stationaryDualLinear g k hk hconn S hconv hactual (n+J+1) x)
    (fun w => G.stationaryDescendantConstant g k hk S J w x 0)
    (G.completedDescendantFrameTopIndex n J)
    (G.completedDescendantFrameTopIndex_injective n J)
    (G.completedDescendantFrameTopIndex_cell n J)
  intro w s
  have hread : G.completedSobolevEquiv hconv hactual (n+J+1) k
      (G.stationaryDualLinear g k hk hconn S hconv hactual (n+J+1) x) =
        G.stationaryCompletedLinear g k hk hconn S (n+J+1) x :=
    (G.completedSobolevEquiv hconv hactual (n+J+1) k).apply_symm_apply _
  rw [hread]
  exact G.stationaryCompletedLinear_descendant_polynomial g k hk hconn S n J w x s

/-- Concrete producer of the complete canonical family. None of the
record's physical identities or bounds remains an external premise. -/
def canonicalTreeFamily (hd : 2 ≤ d)
    (φ : TestFunction G.parent ℝ ⊤)
    (hφ : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1) (hattain : ∃ z, φ z = 1)
    (hframe : tsupport (φ : E d → ℝ) ⊆ (G.frame : Set (E d)))
    (β : Fin G.count → ℝ) :
    CanonicalTreeFamily (G.meshResponseFrame g k hk) S (G.ordinaryCapResponse g k hk hconn)
      (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn)
      β (closure (G.parent : Set (E d)))
      (G.rootEvaluationRadius g k hk) (G.collarUniformRadius g k hk)
      (G.copiedNormBase β) ‖H01_gradient G.parent (H01_test G.parent φ)‖
      (G.frameObservation g k hk S φ) where
  stage := G.completedTrialStage k
  depth := G.physicalTreeDepth g k hk hconn S hconv hactual hd
  copied D J _ := G.copiedGeneration hd k D φ hφ hattain β J
  stationaryPair := by
    intro D J hJD x
    exact G.stationaryH01_wordGeneration_pairing g k hk hconn S hconv hactual hd
      D J hJD φ hframe β x

include hconn hconv hactual in
/-- Conditional canonical certificates with all response comparison,
reaction and physical tree data produced internally. The only remaining
amplification inputs here are the actual expanding pair and its concrete
frame observation. No mesh-depth-dependent constant is assumed. -/
theorem canonical_positive_certificates_of_observed_pair (hd : 2 ≤ d)
    (β : Fin G.count → ℝ) (hβ : ∀ i, |β i| ≤ 1)
    (i₀ : Fin G.count) (hβ₀ : |β i₀| = 1)
    (p : ExpandingPair (childSum ((G.meshResponseFrame g k hk).transfer S)
      (fun i => (G.meshResponseFrame g k hk).weight i*β i)))
    (φ : TestFunction G.parent ℝ ⊤)
    (hφ : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1) (hattain : ∃ z, φ z = 1)
    (hframe : tsupport (φ : E d → ℝ) ⊆ (G.frame : Set (E d)))
    (hobs : 0 < (G.frameObservation g k hk S φ p.x)^2+
      (G.frameObservation g k hk S φ p.y)^2) :
    ∃ (b D₀ : ℕ) (reaction : ℝ) (hready : ∀ J, J < 2*(D₀+b*J)),
      1 ≤ b ∧ 1 ≤ D₀ ∧ 0 < reaction ∧
      ∀ J : ℕ, ∃ cert : PositiveStageCertificate (G.completedTrialStage k (2*(D₀+b*J)))
          (closure (G.parent : Set (E d)))
          (Real.sqrt ((G.frameObservation g k hk S φ p.x)^2+
            (G.frameObservation g k hk S φ p.y)^2)*p.gain^J/12) reaction,
        ∀ z, ‖gradient (cert.input : E d → ℝ) z‖ ≤
          ‖gradient (profileTestLinear G.outer (G.wordProfile φ J) (wordWeight β) : E d → ℝ) z‖ := by
  obtain ⟨θ,hθ,hθ1,hfloor⟩ := (G.meshResponseFrame g k hk).fixedFloor_exists S
  obtain ⟨c,hc,hdom⟩ := (G.meshResponseFrame g k hk).fixed_capDomination_exists S
    (G.ordinaryCapResponse g k hk hconn)
  exact canonicalTreeFamily_positive (G.meshResponseFrame g k hk) S
    (G.ordinaryCapResponse g k hk hconn)
    (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn)
    (G.capResponse_symm g k hk G.capCells_compact G.capCells_interior_nonempty hconn)
    c θ hc hθ hθ1 hfloor hdom β hβ i₀ hβ₀ p
    (G.frameObservation g k hk S φ) hobs (closure (G.parent : Set (E d)))
    (G.rootEvaluationRadius g k hk) (G.collarUniformRadius g k hk)
    (G.copiedNormBase β) ‖H01_gradient G.parent (H01_test G.parent φ)‖
    (G.rootEvaluationRadius_nonneg g k hk) (G.collarUniformRadius_nonneg g k hk)
    (Real.sqrt_nonneg _) (norm_nonneg _)
    (G.canonicalTreeFamily g k hk hconn S hconv hactual hd φ hφ hattain hframe β)

end PhysicalFrameGeometry
end RitzPk
