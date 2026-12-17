import RitzPk.Completion.Geometry.FaithfulLiftH01
import RitzPk.Geometry.CanonicalDualSobolev
import RitzPk.Compatibility.TrustedAffineAdapter
import RitzPk.Geometry.MappedMeshes

/-!
# Lift every computed simplex with a single physical homeomorphism

Keep the original closed affine simplex as its own reference. The exact
physical chart is e.symm and the inverse chart is e. No polynomial degree
is assigned to the geometry. The shared-face maps now agree by identity.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.FaithfulLift
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped NNReal Classical

variable {d n : ℕ} {Ω D : TopologicalSpace.Opens (E d)}
  (M : BoundaryFittedMesh D) (q : Fin n ≃ simplicialTopCells M.complex)
  (hn : 0 < n) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
  (e : E d ≃ₜ E d) (he : e '' (Ω : Set (E d)) = (D : Set (E d)))
  {K : ℝ≥0} (hg : LipschitzWith K e.symm)

def tile (s : simplicialTopCells M.complex) : MappedCell d where
  cell := e.symm '' simplicialTopCellHull M.complex s
  compactCell := (simplicialTopCellHull_isCompact M.complex s).image e.symm.continuous
  refCell := simplicialTopCellHull M.complex s
  boundedRef := simplicialTopCellHull_isBounded M.complex s
  forward := e.symm
  inverse := e
  mapsForward := fun x hx => ⟨x,hx,rfl⟩
  mapsInverse := by
    rintro _ ⟨y,hy,rfl⟩
    simpa only [e.apply_symm_apply] using hy
  leftInverse := fun x _ => e.apply_symm_apply x
  rightInverse := fun x _ => e.symm_apply_apply x
  forwardCont := e.symm.continuous.continuousOn
  inverseCont := e.continuous.continuousOn
  inverseMeasurable := e.continuous.measurable

def mesh : MappedMesh Ω where
  n := n
  nPos := hn
  bounded := hΩ
  T i := tile M e (q i)
  vertices i := physicalTopCellBasis M.complex (q i)
  independent i := (physicalTopCellBasis M.complex (q i)).ind
  refSimplex i := by
    change simplicialTopCellHull M.complex (q i) =
      convexHull ℝ (range (physicalTopCellBasis M.complex (q i)))
    simp only [range_physicalTopCellBasis,simplicialTopCellHull]
  interiorsFit i := by
    change interior (e.symm '' simplicialTopCellHull M.complex (q i)) ⊆ (Ω : Set (E d))
    rw [← e.symm.image_interior,← image_symm e he]
    exact image_mono (M.interior_fit (q i))
  interiorsNonempty i := by
    change (interior (e.symm '' simplicialTopCellHull M.complex (q i))).Nonempty
    rw [← e.symm.image_interior]
    have h : (interior (simplicialTopCellHull M.complex (q i))).Nonempty := by
      simpa only [affineBasisHull,range_physicalTopCellBasis,simplicialTopCellHull] using
        affineBasisHull_interior_nonempty (physicalTopCellBasis M.complex (q i))
    exact h.image _
  cover := by
    change closure (Ω : Set (E d)) =
      ⋃ i : Fin n, e.symm '' simplicialTopCellHull M.complex (q i)
    rw [← image_symm e he,← e.symm.image_closure,← boundaryFittedTopCellUnion_eq_closure M,
      ← Set.image_iUnion]
    apply congrArg (fun U : Set (E d) => e.symm '' U)
    ext x
    constructor
    · intro hx
      obtain ⟨s,hs⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨q.symm s,by simpa only [q.apply_symm_apply] using hs⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨q i,hi⟩
  aeDisjoint := by
    intro i j hij
    change volume ((e.symm '' simplicialTopCellHull M.complex (q i)) ∩
      (e.symm '' simplicialTopCellHull M.complex (q j))) = 0
    rw [← Set.image_inter e.symm.injective]
    exact Host.lipschitzOn_image_null hg.lipschitzOnWith
      (boundaryFittedTopCells_aeDisjoint M (fun h => hij (q.injective h)))

/-- Every vertex subset of the actual reference simplex gives a lifted
face. This includes the empty intersection for disjoint cells. -/
theorem vertex_subset_face (i : Fin n) (s : Finset (E d)) (hs : s ⊆ (q i).val) :
    ∃ t, (mesh M q hn hΩ e he hg).physicalFace i t =
      e.symm '' convexHull ℝ (s : Set (E d)) := by
  let b := physicalTopCellBasis M.complex (q i)
  let t := Finset.univ.filter fun j => b j ∈ s
  have h : b '' (t : Set (Fin (d+1))) = (s : Set (E d)) := by
    ext x
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (Finset.mem_filter.mp hj).2
    · intro hx
      have hx' : x ∈ range b := by
        rw [show range b = ((q i).val : Set (E d)) from range_physicalTopCellBasis _ _]
        exact hs hx
      obtain ⟨j,rfl⟩ := hx'
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
  refine ⟨t,?_⟩
  change e.symm '' convexHull ℝ (b '' (t : Set (Fin (d+1)))) = _
  rw [h]

theorem face_to_face : (mesh M q hn hΩ e he hg).FaceToFace := by
  intro i j _
  let s := (q i).val ∩ (q j).val
  obtain ⟨t,ht⟩ := vertex_subset_face M q hn hΩ e he hg i s Finset.inter_subset_left
  obtain ⟨v,hv⟩ := vertex_subset_face M q hn hΩ e he hg j s Finset.inter_subset_right
  have h : simplicialTopCellHull M.complex (q i) ∩ simplicialTopCellHull M.complex (q j) =
      convexHull ℝ (s : Set (E d)) := by
    simpa only [simplicialTopCellHull,s,Finset.coe_inter] using
      M.complex.convexHull_inter_convexHull (q i).property.1 (q j).property.1
  have h' : ((mesh M q hn hΩ e he hg).T i).cell ∩ ((mesh M q hn hΩ e he hg).T j).cell =
      e.symm '' convexHull ℝ (s : Set (E d)) := by
    change (e.symm '' simplicialTopCellHull M.complex (q i)) ∩
      (e.symm '' simplicialTopCellHull M.complex (q j)) = _
    rw [← h,Set.image_inter e.symm.injective]
  exact ⟨t,v,h'.trans ht.symm,h'.trans hv.symm⟩

theorem compatible : (mesh M q hn hΩ e he hg).CompatibleMaps := by
  intro i j _ s t hs ht
  have href : (mesh M q hn hΩ e he hg).referenceFace i s =
      (mesh M q hn hΩ e he hg).referenceFace j t :=
    e.symm.injective.image_injective (hs.trans ht.symm)
  refine ⟨AffineMap.id ℝ (E d),?_,?_⟩
  · exact ⟨fun _ hx => href ▸ hx,fun _ _ _ _ hh => hh,
      fun x hx => ⟨x,href.symm ▸ hx,rfl⟩⟩
  · intro x _
    rfl

/-- Intersect the given boundary face with one covering top simplex.
No additional purity hypothesis on the chosen boundary witness is needed. -/
theorem boundary_fitted : (mesh M q hn hΩ e he hg).BoundaryFitted := by
  intro x hx
  have hfront : frontier (Ω : Set (E d)) = e.symm '' frontier (D : Set (E d)) := by
    rw [e.symm.image_frontier,image_symm e he]
  rw [hfront] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  obtain ⟨s,hs,hys,hB⟩ := M.boundary_fit y hy
  have hY := frontier_subset_closure hy
  rw [← boundaryFittedTopCellUnion_eq_closure M] at hY
  obtain ⟨v,hv⟩ := mem_iUnion.mp hY
  obtain ⟨i,rfl⟩ := q.surjective v
  let t := (q i).val ∩ s
  have h : simplicialTopCellHull M.complex (q i) ∩ convexHull ℝ (s : Set (E d)) =
      convexHull ℝ (t : Set (E d)) := by
    simpa only [simplicialTopCellHull,t,Finset.coe_inter] using
      M.complex.convexHull_inter_convexHull (q i).property.1 hs
  obtain ⟨a,ha⟩ := vertex_subset_face M q hn hΩ e he hg i t Finset.inter_subset_left
  refine ⟨i,a,?_,?_⟩
  · rw [ha,← h]
    exact ⟨y,⟨hv,hys⟩,rfl⟩
  · rw [ha,← h,hfront]
    exact image_mono (inter_subset_right.trans hB)

end RitzPk.Completion.Geometry.FaithfulLift
