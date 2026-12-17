import RitzPk.Completion.Geometry.PrismGluing
import RitzPk.Completion.Public.AvailableHostGeometry
import RitzPk.Completion.Geometry.SecantAmbient
import RitzPk.Completion.Geometry.PersistentScaledAffine
import RitzMain.Realization.ExactOrderedBackground

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Prism
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.OrderedRefinement
open RitzMain.Geometry.AffineInterpolation CompatibleNodal Metric Set
open scoped NNReal Classical

variable {d : ℕ} {U : TopologicalSpace.Opens (E d)}
    (M : MappedMesh U) (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    {C H : ℝ} {L : ℝ≥0}

theorem tile_subset (i : Fin M.n) :
    (M.T i).cell ⊆ closure (U : Set (E d)) := by
  rw [M.cover]
  exact subset_iUnion (fun j => (M.T j).cell) i

theorem assembly_inj (X : SecantAmbient.Extension (closure (U : Set (E d)))
    (assembled M) C H L) : InjOn (assembled M) (closure (U : Set (E d))) := by
  intro x hx y hy h
  exact X.map.injective ((X.agrees hx).trans (h.trans (X.agrees hy).symm))

include hf hc in
theorem independent_vertices
    (hi : InjOn (assembled M) (closure (U : Set (E d)))) (i : Fin M.n) :
    AffineIndependent ℝ (physicalVertex M i) := by
  let A := nodal (referenceBasis M i) (physicalVertex M i)
  have ha : Function.Injective A := by
    apply Public.AvailableHost.affine_injective_of_injOn (U := (M.T i).refCell)
    · rw [← Public.AvailableHost.referenceBasis_hull M i]
      exact affineBasisHull_interior_nonempty _
    · intro x hx y hy h
      have he := hi (tile_subset M i ((M.T i).mapsForward hx))
        (tile_subset M i ((M.T i).mapsForward hy))
        ((assembly_on_ref M hf hc i hx).trans (h.trans (assembly_on_ref M hf hc i hy).symm))
      exact ((M.T i).leftInverse hx).symm.trans
        ((congrArg (M.T i).inverse he).trans ((M.T i).leftInverse hy))
  have heq : A ∘ M.vertices i = physicalVertex M i := by
    funext a
    exact nodal_vertex (referenceBasis M i) (physicalVertex M i) a
  rw [← heq]
  exact (M.independent i).map' A ha

include hf hc in
/-- Each actual top hull is the image of an original volume cell.
Every boundary point is contained in an image face lying on the boundary. -/
theorem affine_mesh (hb : M.BoundaryFitted)
    (X : SecantAmbient.Extension (closure (U : Set (E d))) (assembled M) C H L)
    (D : TopologicalSpace.Opens (E d)) (hD : X.map '' (U : Set (E d)) = (D : Set (E d))) :
    ∃ N : BoundaryFittedMesh D, ∀ s : simplicialTopCells N.complex,
      ∃ i : Fin M.n, simplicialTopCellHull N.complex s = X.map '' (M.T i).cell := by
  have hi := assembly_inj M X
  have ind := independent_vertices M hf hc hi
  let v : Fin M.n → AffineBasis (Fin (d+1)) ℝ (E d) :=
    fun i => ⟨physicalVertex M i,ind i,
      (ind i).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])⟩
  have hmeet (i j : Fin M.n) :
      convexHull ℝ (range (v i)) ∩ convexHull ℝ (range (v j)) =
      convexHull ℝ (range (v i) ∩ range (v j)) :=
    assembly_vertex_inter M hf hc hi i j
  let K := simplicialComplexFromBases v hmeet
  have htop (s : simplicialTopCells K) :
      ∃ i : Fin M.n, simplicialTopCellHull K s = X.map '' (M.T i).cell := by
    obtain ⟨_,i,hs⟩ := (simplicialComplexFromBases_mem_faces v hmeet s.val).mp s.property.1
    have hsub : s.val ⊆ basisCellVertices (v i) := by
      intro x hx
      change x ∈ (basisCellVertices (v i) : Set (E d))
      rw [coe_basisCellVertices]
      exact hs hx
    have he := Finset.eq_of_subset_of_card_le hsub
      (by rw [physicalBasisCellVertices_card,s.property.2])
    refine ⟨i,?_⟩
    change convexHull ℝ (s.val : Set (E d)) = _
    rw [he,coe_basisCellVertices,X.image_eq (tile_subset M i)]
    exact (assembly_image_cell M hf hc i).symm
  have hspace : K.space = closure (D : Set (E d)) := by
    rw [← hD,← X.map.image_closure,X.image_eq (U := closure (U : Set (E d))) Subset.rfl,
      assembly_image_closure M hf hc]
    exact simplicialComplexFromBases_space v hmeet
  have hint (s : simplicialTopCells K) : interior (simplicialTopCellHull K s) ⊆ D := by
    obtain ⟨i,hi'⟩ := htop s
    change interior (simplicialTopCellHull K s) ⊆ (D : Set (E d))
    rw [hi',← X.map.image_interior,← hD]
    exact image_mono (M.interiorsFit i)
  refine ⟨{ complex := K
            finite_faces := simplicialComplexFromBases_finite_faces v hmeet
            carrier_eq := hspace
            interior_fit := hint
            boundary_fit := ?_ },htop⟩
  intro y hy
  rw [← hD,← X.map.image_frontier] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨i,s,hxs,hs⟩ := hb x hx
  let t := s.image (physicalVertex M i)
  have ht : (t : Set (E d)) = physicalVertex M i '' (s : Set (Fin (d+1))) := by
    simp only [t,Finset.coe_image]
  have himg : convexHull ℝ (t : Set (E d)) = X.map '' M.physicalFace i s := by
    rw [ht,X.image_eq (hs.trans frontier_subset_closure),assembly_image_face M hf hc]
  have hym : X.map x ∈ convexHull ℝ (t : Set (E d)) :=
    by rw [himg]; exact mem_image_of_mem X.map hxs
  refine ⟨t,?_,hym,?_⟩
  · apply (simplicialComplexFromBases_mem_faces v hmeet t).mpr
    refine ⟨convexHull_nonempty_iff.mp ⟨_,hym⟩,i,?_⟩
    rw [ht]
    exact image_subset_range _ _
  · rw [himg,← hD,← X.map.image_frontier]
    exact image_mono hs

/-- True diameter and inscribed-ball bounds for the complete image.
Only the two metric estimates for the ambient extension are used. -/
theorem image_metrics_at [NeZero d] {h : ℝ}
    (X : SecantAmbient.Extension (closure (U : Set (E d))) (assembled M) C h L)
    {a b κ : ℝ} (hκ : 0 < κ) (hshape : M.ShapeBound κ)
    (hs : ∀ i, a*H ≤ diam (M.T i).cell ∧ diam (M.T i).cell ≤ b*H)
    (i : Fin M.n) :
    let S := X.map '' (M.T i).cell
    ((a/2)*H ≤ diam S ∧ diam S ≤ (2*b)*H) ∧
    0 < physicalInradius S ∧ diam S / physicalInradius S ≤ 4*κ := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hfwd : LipschitzWith ⟨2,h2.le⟩ X.map := LipschitzWith.of_dist_le_mul X.forward
  have hinv : LipschitzWith ⟨2,h2.le⟩ X.map.symm := LipschitzWith.of_dist_le_mul X.backward
  have hne := (M.interiorsNonempty i).mono interior_subset
  obtain ⟨hlo,hup,hr⟩ := PersistentFixed.homeomorph_metric_bounds_two
    X.map h2 h2 hfwd hinv hne (M.T i).compactCell.isBounded
  obtain ⟨hp,hq⟩ := hshape i
  have hq' := (div_le_iff₀ hp).mp hq
  have hp' := (half_pos hp).trans_le hr
  refine ⟨⟨?_,?_⟩,hp',(div_le_iff₀ hp').mpr ?_⟩
  · linarith [(hs i).1]
  · linarith [(hs i).2]
  · linarith [mul_le_mul_of_nonneg_left hr hκ.le]

/-- The single-scale case retained for the original curved-prism API. -/
theorem image_metrics [NeZero d]
    (X : SecantAmbient.Extension (closure (U : Set (E d))) (assembled M) C H L)
    {a b κ : ℝ} (hκ : 0 < κ) (hshape : M.ShapeBound κ)
    (hs : ∀ i, a*H ≤ diam (M.T i).cell ∧ diam (M.T i).cell ≤ b*H)
    (i : Fin M.n) :
    let S := X.map '' (M.T i).cell
    ((a/2)*H ≤ diam S ∧ diam S ≤ (2*b)*H) ∧
    0 < physicalInradius S ∧ diam S / physicalInradius S ≤ 4*κ :=
  image_metrics_at M X hκ hshape hs i

end RitzPk.Completion.Geometry.Prism
