import RitzPk.Completion.Public.RegularPhysicalFamily
import RitzPk.Completion.Public.RegularHolderPowers

/-! Smooth partitions and the scalar exponent are independent of
the higher-order normalization problem. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric MeasureTheory
open scoped Topology ENNReal Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def regularTransportExponent (m : ℕ) (α : ℝ) : ℝ := if m=1 then α else 1

@[simp] theorem regularTransportExponent_one (α : ℝ) :
    regularTransportExponent 1 α=α := by simp [regularTransportExponent]

theorem regularTransportExponent_of_two_le {m : ℕ} (hm : 2 ≤ m) (α : ℝ) :
    regularTransportExponent m α=1 := by simp [regularTransportExponent,show m≠1 by omega]

theorem regularTransportExponent_pos {m : ℕ} {α : ℝ} (hα : 0 < α) :
    0 < regularTransportExponent m α := by
  by_cases hm : m=1 <;> simp [regularTransportExponent,hm,hα]

/-- A single finite partition and smooth piece extensions; later
finite-order views retain these identical pieces and maps. -/
structure PiecewiseSmoothOn (f : E d → E d) (K : Set (E d))
    extends PiecewiseRegularOn f K 1 where
  smooth : ∀ i, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (extension i) (neighborhood i)

def PiecewiseSmoothOn.atOrder {f : E d → E d} {K : Set (E d)}
    (P : PiecewiseSmoothOn f K) (m : ℕ) : PiecewiseRegularOn f K m where
  count := P.count
  positive := P.positive
  vertices := P.vertices
  independent := P.independent
  cover := P.cover
  interiorsDisjoint := P.interiorsDisjoint
  extension := P.extension
  neighborhood := P.neighborhood
  neighborhood_open := P.neighborhood_open
  contains := P.contains
  regular := fun i => (P.smooth i).of_le (WithTop.coe_le_coe.mpr (show (m : ℕ∞) ≤ ⊤ from le_top))
  agrees := P.agrees

namespace TransportedMeshRefinement
open RitzPk.Completion.Geometry.Host
open scoped NNReal Classical

/-- The affine child enumeration and the null-set argument are those
of RegularTransportPieces.pieces. Use the actual smooth extensions on
these same pieces, with one neighborhood per child. -/
theorem smoothPieces {R : FixedRealization Ω} {N : MappedMesh Ω} {f : E d → E d}
    (S : TransportedMeshRefinement R.mesh N f) {g : E d → E d}
    (h : Function.LeftInverse g f) {L : ℝ≥0} (hg : LipschitzWith L g)
    (Y : ∀ i, SmoothCellGeometry (N.T i)) (j : Fin R.mesh.n) :
    Nonempty (PiecewiseSmoothOn (f ∘ (R.mesh.T j).forward) (R.mesh.T j).refCell) := by
  let reg (i : Fin N.n) := (Y i).forward
  classical
  let I := {i : Fin N.n // S.parent i = j}
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let b (i : Fin n) := (e i).val
  have hb (i : Fin n) : S.parent (b i) = j := (e i).property
  choose A hA using S.reference_equiv
  let v (i : Fin n) := (A (b i)) ∘ N.vertices (b i)
  let W (i : Fin n) := (A (b i)).symm.toAffineMap
  have hW (i : Fin n) : ContDiff ℝ (↑(⊤ : ℕ∞)) (W i : E d → E d) :=
    contDiff_infty.mpr (fun r => affine_regular (W i) r)
  have hi (i : Fin n) : convexHull ℝ (range (v i)) =
      S.reference (b i) '' (N.T (b i)).refCell := by
    rw [N.refSimplex,← hA,(A (b i)).toAffineMap.image_convexHull]
    exact congrArg (convexHull ℝ) (Set.range_comp _ _)
  have hw (i : Fin n) (x : E d) : W i (S.reference (b i) x) = x := by
    rw [← hA]
    exact (A (b i)).symm_apply_apply _
  have hcover : (⋃ i, convexHull ℝ (range (v i))) = (R.mesh.T j).refCell := by
    simp only [hi]
    rw [← S.reference_cover h j]
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi'⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e i,hi'⟩
    · intro hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      obtain ⟨i,rfl⟩ := e.surjective a
      exact mem_iUnion.mpr ⟨i,ha⟩
  have hpos : 0 < n := by
    obtain ⟨x,hx⟩ := R.mesh.interiorsNonempty j
    have hx' := (R.mesh.T j).mapsInverse (interior_subset hx)
    rw [← S.reference_cover h j] at hx'
    obtain ⟨i,_⟩ := mem_iUnion.mp hx'
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  refine ⟨⟨⟨n,hpos,v,fun i => (N.independent (b i)).map' (A (b i)).toAffineMap
    (A (b i)).injective,hcover,?_,fun i => (N.T (b i)).forward ∘ W i,
    fun i => W i ⁻¹' (reg (b i)).neighborhood,
    fun i => (reg (b i)).neighborhood_open.preimage (hW i).continuous,?_,?_,?_⟩,?_⟩⟩
  · intro i l hil
    rw [hi,hi]
    apply Set.disjoint_left.mpr
    intro x hxi hxl
    have hne : b i ≠ b l := fun he => hil (e.injective (Subtype.ext he))
    let T := R.mesh.T j
    let B := (N.T (b i)).cell ∩ (N.T (b l)).cell
    have hnull : volume (g '' B) = 0 :=
      lipschitzOn_image_null hg.lipschitzOnWith (N.aeDisjoint hne)
    have hm : volume (T.inverse '' (T.cell ∩ (g '' B))) = 0 :=
      closedCell_inverse_image_null T (R.chartBiLipschitz j) inter_subset_left
        (measure_mono_null inter_subset_right hnull)
    have hmeet : (interior (S.reference (b i) '' (N.T (b i)).refCell) ∩
        interior (S.reference (b l) '' (N.T (b l)).refCell)).Nonempty := ⟨x,hxi,hxl⟩
    apply ((isOpen_interior.inter isOpen_interior).measure_pos volume hmeet).ne'
    apply measure_mono_null _ hm
    intro y hy
    obtain ⟨hy',hyi,hinv⟩ := S.preimage_piece h (b i) (hb i) (interior_subset hy.1)
    have hyl := (S.preimage_piece h (b l) (hb l) (interior_subset hy.2)).2.1
    have hcell : g (f (T.forward y)) ∈ T.cell := by
      rw [h (T.forward y)]
      exact T.mapsForward hy'
    exact ⟨g (f (T.forward y)),⟨hcell,⟨f (T.forward y),⟨hyi,hyl⟩,rfl⟩⟩,hinv⟩
  · intro i
    rw [hi]
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_preimage,hw]
    exact (reg _).contains hx
  · intro i
    exact (reg (b i)).regular.comp ((affine_regular (W i) 1).contDiffOn) (fun _ hx => hx)
  · intro i
    rw [hi]
    rintro _ ⟨x,hx,rfl⟩
    rw [Function.comp_apply,hw]
    exact (S.reference_piece (b i) (hb i) hx).2
  · intro i
    exact (Y (b i)).forwardSmooth.comp (hW i).contDiffOn (fun _ hx => hx)

end TransportedMeshRefinement

end RitzPk.Completion.Public
