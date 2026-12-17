import RitzMain.Geometry.SimilarityBoundaryTransport
import RitzPk.Completion.Core.AffineInsertionCanonicalGeometry
import RitzPk.Completion.Core.AffineInsertionPlacedCertificate
import RitzPk.Completion.Core.AffineInsertionScales
import RitzPk.Completion.Core.AffineSelection

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Geometry.OrderedRefinement (simplexHostCenter)
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry Set Metric MeasureTheory
open scoped Classical Distributions ENNReal

variable {n k : ℕ}

/-- Translate once to the canonical center and then place the core in its
actual host. The composite is exactly one physical positive similarity. -/
theorem affinePlacement_after_center
    (K : _root_.Geometry.SimplicialComplex ℝ (E (n+1)))
    (center c : E (n+1)) {r : ℝ} (hr : 0 < r) :
    physicalPlacedStageComplex
      (physicalPlacedStageComplex K (-center) 1 (by norm_num)) c r hr =
      physicalPlacedStageComplex K (c-r • center) r hr := by
  have he : (physicalSectionScaleAffine c r).comp
      (physicalSectionScaleAffine (-center) 1) =
      physicalSectionScaleAffine (c-r • center) r := by
    ext x
    simp only [AffineMap.comp_apply, physicalSectionScaleAffine_apply,
      physicalSectionScale, one_smul, smul_add, smul_neg, sub_eq_add_neg, add_assoc]
  unfold physicalPlacedStageComplex
  rw [RitzMain.Geometry.Collar.simplicialComplexAffineImage_comp]
  ext s
  simp only [simplicialComplexAffineImage_faces, he]

/-- The same exact composition identifies the whole actual placed body,
not just its vertices, selected nodes, or open carrier. -/
theorem affineSectionScale_after_center
    (center c : E (n+1)) (r : ℝ) (T : Set (E (n+1))) :
    physicalSectionScale c r '' (physicalSectionScale (-center) 1 '' T) =
      physicalSectionScale (c-r • center) r '' T := by
  rw [Set.image_image]
  congr 1
  funext x
  simp only [Function.comp_apply, physicalSectionScale, one_smul, smul_add,
    smul_neg, sub_eq_add_neg, add_assoc]

namespace EnclosedSeed
variable (S : EnclosedSeed (n+1) k) (hk : 0 < k) (I : S.CanonicalInputs hk)

/-- Actual certificates and physical mesh bounds, before scalar
calibration. The support and all geometric/source constants precede m
and J. The energy estimate is for the very source stored in the returned
completion, rather than for an unrelated comparison function. -/
theorem canonical_affine_completions (hd : 2 ≤ n+1)
    (Ω : TopologicalSpace.Opens (E (n+1)))
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty) (M₀ : BoundaryFittedMesh Ω)
    (H : AffineHierarchy Ω M₀) :
    ∃ (K : Set (E (n+1))) (start : ℕ) (η a b κ C : ℝ),
      IsCompact K ∧ K ⊆ (Ω : Set (E (n+1))) ∧
      0 < η ∧ 0 < a ∧ a ≤ 1 ∧ 0 < b ∧ 0 < κ ∧
      ∀ m, start ≤ m → ∀ J, ∃ P : AffineCompletion Ω hΩ k K
          (I.signal*I.growth^J) I.reaction κ,
        P.mesh.minDiameter ≤ P.mesh.maxDiameter ∧
        a*dyadic m*I.ratio^(2*(I.intercept+I.slope*J)) ≤ P.mesh.minDiameter ∧
        P.mesh.maxDiameter ≤ b*dyadic m ∧
        ‖H01_gradient Ω (H01_test Ω P.certificate.input)‖^2 ≤
          (dyadic m*η)^((n+1)-2) * (C/I.ratio^(2*(I.intercept+I.slope*J)))^2 := by
  obtain ⟨center, x, R, start, η, hη, a, b, κ, hcenter,
    hR, hK, hKΩ, ha, ha1, hb, hκ, hfamily⟩ :=
    S.canonicalCore_uniform_insertions hk I Ω M₀ H hne
  let K₀ := closure (S.geometry.outer : Set (E (n+1)))
  have hK₀ : IsCompact K₀ := (I.input 0).bounded.isCompact_closure
  let C := I.sourceGradient * ‖compactIndicatorL2 K₀ hK₀‖
  refine ⟨closedBall x R, start, η, a, b, κ, C,
    hK, hKΩ, hη, ha, ha1, hb, hκ, ?_⟩
  intro m hm J
  obtain ⟨host, hhost, hmesh⟩ := hfamily m hm
  obtain ⟨N, hretain, hbody, hshape, hminmax, hmin, hmax⟩ := hmesh J
  let c := simplexHostCenter (physicalTopCellBasis (H.mesh m).complex host)
  let r := dyadic m * η
  have hr : 0 < r := mul_pos (dyadic_pos m) hη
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
  have hDΩ : affinePlacedOpen t hr S.geometry.outer ≤ Ω := by
    intro y hy
    change y ∈ physicalSectionScale t r '' (S.geometry.outer : Set (E (n+1))) at hy
    exact hKΩ (hbody' (Set.image_mono subset_closure hy))
  have hsupp₀ : tsupport ((I.input J).w : E (n+1) → ℝ) ⊆ K₀ :=
    (I.input J).w.tsupport_subset.trans subset_closure
  have hsupp : physicalSectionScale t r '' tsupport ((I.input J).w : E (n+1) → ℝ) ⊆
      closedBall x R := (Set.image_mono hsupp₀).trans hbody'
  letI : Fintype (simplicialTopCells (I.input J).mesh.complex) :=
    (simplicialTopCells_finite _ (I.input J).mesh.finite_faces).fintype
  let G : ConvexCellCover S.geometry.outer (simplicialTopCellHull (I.input J).mesh.complex) :=
    affineMeshConvexCover (I.input J).mesh S.outerConvex S.outerActual ⟨center, hcenter⟩
  let P : AffineCompletion Ω hΩ k (closedBall x R) (I.signal*I.growth^J) I.reaction κ := {
    mesh := N
    certificate := affineCanonical_placedGlobalCertificate hd hΩ (I.input J) G t hr N
      hDΩ hretain' (closedBall x R) hsupp (I.positive J)
    shape := hshape
    K_interior := hKΩ }
  refine ⟨P, hminmax, hmin, hmax, ?_⟩
  have hE := affineCanonical_placedGlobalCertificate_energy hd hΩ (I.input J) G t hr N
    hDΩ hretain' (closedBall x R) hsupp (I.positive J) K₀ hK₀ hsupp₀
  simpa only [C, div_mul_eq_mul_div] using hE

include I in
/-- The original complete supply is constructed from the original seed
and hierarchy. All physical completions are the ones built above. Their
canonical doubled depth, actual signed signal and all-free-probe reaction
are unchanged; only the two scalar size factors are regrouped. -/
theorem canonical_affine_supply (hd : 2 ≤ n+1)
    (Ω : TopologicalSpace.Opens (E (n+1)))
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty) (M₀ : BoundaryFittedMesh Ω)
    (H : AffineHierarchy Ω M₀) :
    Nonempty (AffineSupplyData Ω (fun _ => Ω) (fun _ => hΩ) k) := by
  obtain ⟨K, start, η, a, b, κ, C, hK, hKΩ, hη, ha, ha1, hb, hκ, hcomplete⟩ :=
    S.canonical_affine_completions hk I hd Ω hΩ hne M₀ H
  let complete : ∀ m, start ≤ m → ∀ J,
      AffineCompletion Ω hΩ k K (I.signal*I.growth^J) I.reaction κ :=
    fun m hm J => (hcomplete m hm J).choose
  refine ⟨{
    contained := fun _ => le_rfl
    K := K, compact := hK, inAmbient := hKΩ
    start := start
    a := AffineInsertionScale.minConstant a I.ratio I.intercept
    b := b
    rho := AffineInsertionScale.ratio I.ratio I.slope
    B := AffineInsertionScale.energyBase I.ratio I.slope
    c := I.signal, gamma := I.growth, reaction := I.reaction, shape := κ
    energy := AffineInsertionScale.energyConstant η C I.ratio I.intercept (n+1)
    a_pos := AffineInsertionScale.minConstant_pos I.intercept ha I.ratio_pos
    a_le_one := AffineInsertionScale.minConstant_le_one I.intercept ha.le ha1
      I.ratio_pos.le I.ratio_lt_one.le
    b_pos := hb
    rho_pos := AffineInsertionScale.ratio_pos I.slope I.ratio_pos
    rho_lt_one := AffineInsertionScale.ratio_lt_one I.ratio_pos I.ratio_lt_one I.slope_pos
    B_nonneg := AffineInsertionScale.energyBase_nonneg I.slope I.ratio_pos.le
    c_pos := I.signal_pos, gamma_gt_one := I.growth_gt_one
    reaction_pos := I.reaction_pos, shape_pos := hκ
    energy_nonneg := AffineInsertionScale.energyConstant_nonneg C I.ratio
      I.intercept (n+1) hη.le
    supply := {
      complete := complete
      minmax := ?_
      energy := ?_ } }⟩
  · intro m hm J
    have hp := (hcomplete m hm J).choose_spec
    refine ⟨hp.1, ?_, hp.2.2.1⟩
    rw [AffineInsertionScale.min_identity]
    exact hp.2.1
  · intro hd3 m hm J
    have hp := (hcomplete m hm J).choose_spec
    exact hp.2.2.2.trans
      (AffineInsertionScale.energy_bound C I.intercept I.slope (n+1) m J
        hη.le I.ratio_pos.le hd3)

end EnclosedSeed

end RitzPk.Completion
