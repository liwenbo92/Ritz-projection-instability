import RitzPk.Completion.Public.PersistentSeedTransfer

/-! Produce one family of genuine fitted fillings on the physical
reservoir. The outer collar is independent of the seed generation.
Returning it to a sibling keeps its complete outer template. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.SeedGrid
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open AvailableHost PersistentFrozen SuppliedFamily

/-- In contrast with a bank specified only by a signed certificate,
retain the *exact* core faces and identify every remaining top cell. -/
structure Bank (I : Grid.InitialReservoir R) (K : S.CanonicalInputs hk) where
  chart : Chart I
  center : E (n+1)
  (η w κ : ℝ)
  η_pos : 0 < η
  w_pos : 0 < w
  κ_pos : 0 < κ
  basis : AffineBasis (Fin (n+1+1)) ℝ (E (n+1))
  hull : affineBasisHull basis = I.support
  body : physicalSectionScale center η '' closure (S.geometry.outer : Set (E (n+1))) ⊆
    interior I.support
  mesh : ℕ → BoundaryFittedMesh (hostOpen I.subdivision.mesh I.cell)
  boundary : ∀ J, simplexBoundaryComplex basis ≤ (mesh J).complex
  shape : ∀ J, (mesh J).ShapeBound κ
  minimum : ∀ J, w * K.ratio^(2*(K.intercept+K.slope*J)) ≤ (mesh J).minDiameter
  retained : ∀ J, (affinePlacedMesh (K.input J).mesh center η_pos).complex ≤ (mesh J).complex
  remainder : ∀ J (s : simplicialTopCells (mesh J).complex),
    s.val ∉ (affinePlacedMesh (K.input J).mesh center η_pos).complex.faces →
      w ≤ diam (simplicialTopCellHull (mesh J).complex s)

set_option maxHeartbeats 800000 in
theorem bank_exists (I : Grid.InitialReservoir R)
    (ha : R.mesh.WholeMapAffine (I.subdivision.parent I.cell)) (K : S.CanonicalInputs hk) :
    Nonempty (Bank I K) := by
  obtain ⟨T⟩ := chart_exists I ha
  let M := I.subdivision.mesh
  let D := diam I.support
  let u := physicalInradius I.support
  have hu : 0 < u := physicalInradius_pos_of_nonempty_interior I.support_compact.isBounded
    (M.interiorsNonempty I.cell)
  let κ₀ := D/u+1
  have hκ₀ : 0 < κ₀ := add_pos_of_nonneg_of_pos (div_nonneg diam_nonneg hu.le) zero_lt_one
  have hs : D/u ≤ κ₀ := le_add_of_nonneg_right zero_le_one
  let b := physicalBasis M I.cell T.affine
  have he : affineBasisHull b = I.support := physicalBasis_hull M I.cell T.affine
  have hD : 0 < D := by
    change 0 < diam I.support
    rw [← he]
    exact (AffineSimplexNormalization.physical_ball_of_shape (by omega : 0 < n+1) b hκ₀
      (by rw [he]; exact hu) (by rw [he]; exact hs)).1
  obtain ⟨z,ρ,hρ,a,b',κ,N,_,ha',_,hκ,hfill⟩ := S.availableHostFillings hk K κ₀ hκ₀
  obtain ⟨F⟩ := hfill M I.cell T.affine ⟨hu,hs⟩ hD
  refine ⟨{
    chart := T, center := F.placement, η := F.scale, w := a*D, κ := κ
    η_pos := F.scale_pos, w_pos := mul_pos ha' hD, κ_pos := hκ
    basis := b, hull := he, body := F.placed_body_inside, mesh := F.mesh
    shape := F.mesh_shape, minimum := F.mesh_minimum_lower, retained := F.placed_complex_le
    boundary := ?_, remainder := ?_ }⟩
  · intro J s hs
    change s ∈ (simplexBoundaryComplex (physicalBasis M I.cell T.affine)).faces at hs
    rw [← F.outer J] at hs
    exact hs.1
  · intro J s hs
    have hface : s.val ∈ (F.fill J).faces := s.property.1
    rw [F.faces J,EnclosedSeed.centeredCanonicalComplex,affinePlacement_after_center] at hface
    rcases hface with hface | hface
    · exact (hs hface).elim
    · exact (F.collarBounds.2 ⟨s.val,hface,s.property.2⟩).1

namespace Bank
variable (D : Bank I K) {q : ℕ} (X : ReservoirState I q) (g : ℕ) (hg : 0 < g)

/-- The source generation is always J = j+1, including j = 0. -/
def filling (j : ℕ) :
    BoundaryFittedMesh (FixedHost.referenceOpen (X.fine g).mesh (X.host g hg)) :=
  Host.referenceAffineMeshOn (D.chart.back (q+g)) (D.mesh (j+1)) (D.chart.back_open X g hg)

local instance (priority := high) decEqPersistentSeedBank : DecidableEq (E (n+1)) :=
  fun a b => Classical.propDecidable (a=b)

theorem vertices :
    (basisCellVertices D.basis).image (D.chart.back (q+g)).toAffineMap =
      basisCellVertices (FixedChart.referenceBasis (X.fine g).mesh (X.host g hg)) := by
  let e := D.chart.back (q+g)
  have hQ : (hostOpen I.subdivision.mesh I.cell : Set (E (n+1))) =
      interior (affineBasisHull D.basis) := by rw [D.hull] <;> rfl
  let M := Host.referenceAffineMeshOn e (unsplitReferenceTemplate D.basis hQ)
    (D.chart.back_open X g hg)
  let N := referenceTemplate (X.fine g).mesh (X.host g hg)
  apply meshFace_eq_of_hull_eq M N
  · exact simplicialComplexAffineImage_image_face (unsplitReferenceTemplate D.basis hQ).complex
      e.toAffineMap e.injective (fullSimplexComplex_cell_mem D.basis)
  · exact fullSimplexComplex_cell_mem (FixedChart.referenceBasis (X.fine g).mesh (X.host g hg))
  · rw [convexHull_finset_affineImage,coe_basisCellVertices,coe_basisCellVertices]
    change D.chart.back (q+g) '' affineBasisHull D.basis =
      affineBasisHull (FixedChart.referenceBasis (X.fine g).mesh (X.host g hg))
    rw [D.hull,D.chart.back_image X g hg,FixedChart.referenceBasis_hull]

theorem outer (j : ℕ) :
    simplexBoundaryComplex (FixedChart.referenceBasis (X.fine g).mesh (X.host g hg)) ≤
      (D.filling X g hg j).complex := by
  let e := D.chart.back (q+g)
  have hv : (basisCellVertices D.basis).image e.toAffineMap = _ := D.vertices X g hg
  intro t ht
  let s := t.image e.symm.toAffineMap
  have hback : s.image e.toAffineMap = t := by
    dsimp only [s]
    rw [Finset.image_image]
    have heq : (e.toAffineMap : E (n+1) → E (n+1)) ∘ e.symm.toAffineMap = id := by
      funext x
      exact e.apply_symm_apply x
    rw [heq,Finset.image_id]
  have hsV : s ⊆ basisCellVertices D.basis := by
    apply (Finset.image_subset_image_iff (show Function.Injective e.toAffineMap from e.injective)).mp
    rw [hback,hv]
    exact ht.2.1
  have hsneq : s ≠ basisCellVertices D.basis := by
    intro hs
    apply ht.2.2
    rw [← hback,hs,hv]
  have hs : s ∈ (simplexBoundaryComplex D.basis).faces := ⟨ht.1.image e.symm,hsV,hsneq⟩
  rw [← hback]
  exact simplicialComplexAffineImage_image_face (D.mesh (j+1)).complex e.toAffineMap e.injective
    (D.boundary (j+1) hs)

def floor : ℝ := (D.w * K.ratio^(2*(K.intercept+K.slope))) / D.chart.C

theorem floor_pos : 0 < D.floor :=
  div_pos (mul_pos D.w_pos (pow_pos K.ratio_pos _)) D.chart.positive

/-- The extra factor K.ratio^(2*K.slope) stays in the reference budget
because the stored birth stamp is j and the catalogue index is j+1. -/
theorem estimates (j : ℕ) :
    D.floor * dyadic (q+g) * (K.ratio^(2*K.slope))^j ≤ (D.filling X g hg j).minDiameter ∧
      (D.filling X g hg j).ShapeBound (D.chart.C^2 * D.κ) := by
  have h := scaled_affineMesh_bounds (D.mesh (j+1))
    (I.subdivision.mesh.interiorsNonempty I.cell) (D.chart.back (q+g))
    (dyadic_pos _) D.chart.positive (D.chart.scaled (q+g)) (D.shape (j+1))
  refine ⟨le_trans ?_ ((mul_le_mul_of_nonneg_left (D.minimum (j+1))
    (div_pos (dyadic_pos (q+g)) D.chart.positive).le).trans h.1),h.2⟩
  apply le_of_eq
  rw [show 2*(K.intercept+K.slope*(j+1)) =
    2*(K.intercept+K.slope)+(2*K.slope)*j by ring, pow_add, pow_mul K.ratio (2*K.slope) j]
  unfold floor
  ring

end Bank
end RitzPk.Completion.Public.PolynomialHistory.SeedGrid
