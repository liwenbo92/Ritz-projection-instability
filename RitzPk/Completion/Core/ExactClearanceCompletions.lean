import RitzPk.Completion.Core.ExactClearanceInsertions
import RitzPk.Completion.Core.AffineInsertionSupply

/-!
# Complete positive certificates on the selected inner domains

Compose the two similarities on both the inserted complex and its
closed outer body. Apply the same global certificate to the actual
mesh that carries the diameter and boundary-contact estimates.
The physical source pays the exponent d−2 before scheduling.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Geometry.OrderedRefinement (simplexHostCenter)
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar Set Metric MeasureTheory
open RitzPk.Completion.Geometry
open scoped Classical Distributions ENNReal

namespace EnclosedSeed
variable {n k : ℕ}

theorem canonical_moving_completions
    (S : EnclosedSeed (n+1) k) (hk : 0 < k) (I : S.CanonicalInputs hk)
    (hd : 2 ≤ n+1) (Ω : TopologicalSpace.Opens (E (n+1)))
    (Q : MovingGrid Ω) :
    ∃ (K : Set (E (n+1))) (start : ℕ) (η a κ C : ℝ),
      IsCompact K ∧ K ⊆ (Ω : Set (E (n+1))) ∧
      0 < η ∧ 0 < a ∧ a ≤ 1 ∧ 0 < κ ∧
      ∀ m, start ≤ m → ∀ J,
        ∃ P : AffineCompletion (Q.domain m)
          (Q.domain_bounded m) k K (I.signal*I.growth^J) I.reaction κ,
          P.mesh.minDiameter ≤ P.mesh.maxDiameter ∧
          a*Q.scale m*I.ratio^(2*(I.intercept+I.slope*J)) ≤ P.mesh.minDiameter ∧
          P.mesh.maxDiameter ≤ Q.b*Q.scale m ∧
          ‖H01_gradient (Q.domain m)
            (H01_test (Q.domain m) P.certificate.input)‖^2 ≤
              (Q.scale m*η)^((n+1)-2) * (C/I.ratio^(2*(I.intercept+I.slope*J)))^2 ∧
          topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1))) P.mesh.complex =
            topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1)))
              (Q.mesh m).complex := by
  obtain ⟨center, x, R, start, η, hη, a, κ, hcenter,
    _, hK, hKΩ, ha, ha1, hκ, hfamily⟩ :=
    S.canonicalCore_moving_insertions hk I Ω Q
  let K₀ := closure (S.geometry.outer : Set (E (n+1)))
  have hK₀ : IsCompact K₀ := (I.input 0).bounded.isCompact_closure
  let C := I.sourceGradient * ‖compactIndicatorL2 K₀ hK₀‖
  refine ⟨closedBall x R, start, η, a, κ, C, hK, hKΩ, hη, ha, ha1, hκ, ?_⟩
  intro m hm J
  obtain ⟨hKD, host, hmesh⟩ := hfamily m hm
  obtain ⟨N, hretain, hbody, hshape, hminmax, hmin, hmax, hcontact⟩ := hmesh J
  let c := simplexHostCenter (physicalTopCellBasis (Q.mesh m).complex host)
  let r := Q.scale m * η
  have hr : 0 < r := mul_pos (Q.scale_pos m) hη
  let t := c-r • center
  have hretain' : (affinePlacedMesh (I.input J).mesh t hr).complex ≤ N.complex := by
    change physicalPlacedStageComplex
      (physicalPlacedStageComplex (I.input J).mesh.complex (-center) 1 (by norm_num))
      c r hr ≤ N.complex at hretain
    rw [affinePlacement_after_center] at hretain
    exact hretain
  have hbody' : physicalSectionScale t r '' K₀ ⊆ closedBall x R := by
    change physicalSectionScale c r '' (physicalSectionScale (-center) 1 '' K₀) ⊆
      closedBall x R at hbody
    rw [affineSectionScale_after_center] at hbody
    exact hbody
  have hD : affinePlacedOpen t hr S.geometry.outer ≤ Q.domain m := by
    intro y hy
    change y ∈ physicalSectionScale t r '' (S.geometry.outer : Set (E (n+1))) at hy
    exact hKD (hbody' (Set.image_mono subset_closure hy))
  have hsupp₀ : tsupport ((I.input J).w : E (n+1) → ℝ) ⊆ K₀ :=
    (I.input J).w.tsupport_subset.trans subset_closure
  have hsupp : physicalSectionScale t r '' tsupport ((I.input J).w : E (n+1) → ℝ) ⊆
      closedBall x R := (Set.image_mono hsupp₀).trans hbody'
  letI : Fintype (simplicialTopCells (I.input J).mesh.complex) :=
    (simplicialTopCells_finite _ (I.input J).mesh.finite_faces).fintype
  let cover : ConvexCellCover S.geometry.outer
      (simplicialTopCellHull (I.input J).mesh.complex) :=
    affineMeshConvexCover (I.input J).mesh S.outerConvex S.outerActual ⟨center, hcenter⟩
  let P : AffineCompletion (Q.domain m) (Q.domain_bounded m)
      k (closedBall x R) (I.signal*I.growth^J) I.reaction κ := {
    mesh := N
    certificate := affineCanonical_placedGlobalCertificate hd (Q.domain_bounded m)
      (I.input J) cover t hr N hD hretain' (closedBall x R) hsupp (I.positive J)
    shape := hshape
    K_interior := hKD }
  refine ⟨P, hminmax, hmin, hmax, ?_, hcontact⟩
  have hE := affineCanonical_placedGlobalCertificate_energy hd (Q.domain_bounded m)
    (I.input J) cover t hr N hD hretain' (closedBall x R) hsupp (I.positive J) K₀ hK₀ hsupp₀
  simpa only [C, div_mul_eq_mul_div] using hE

theorem canonical_exact_clearance_completions
    (S : EnclosedSeed (n+1) k) (hk : 0 < k) (I : S.CanonicalInputs hk)
    (hd : 2 ≤ n+1) (Ω : TopologicalSpace.Opens (E (n+1)))
    (Q : ExactClearanceHierarchy Ω) :
    ∃ (K : Set (E (n+1))) (start : ℕ) (η a κ C : ℝ),
      IsCompact K ∧ K ⊆ (Ω : Set (E (n+1))) ∧
      0 < η ∧ 0 < a ∧ a ≤ 1 ∧ 0 < κ ∧
      ∀ m, start ≤ m → ∀ J,
        ∃ P : AffineCompletion (Q.domain m)
          (Q.domain_bounded m) k K (I.signal*I.growth^J) I.reaction κ,
          P.mesh.minDiameter ≤ P.mesh.maxDiameter ∧
          a*Q.scale m*I.ratio^(2*(I.intercept+I.slope*J)) ≤ P.mesh.minDiameter ∧
          P.mesh.maxDiameter ≤ Q.b*Q.scale m ∧
          ‖H01_gradient (Q.domain m)
            (H01_test (Q.domain m) P.certificate.input)‖^2 ≤
              (Q.scale m*η)^((n+1)-2) * (C/I.ratio^(2*(I.intercept+I.slope*J)))^2 ∧
          topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1))) P.mesh.complex =
            topCellBoundaryContactFaces (n+1) (Q.domain m : Set (E (n+1)))
              (Q.mesh m).complex :=
  S.canonical_moving_completions hk I hd Ω Q.moving

end EnclosedSeed
end RitzPk.Completion
