import RitzMain.Realization.HostPerturbationGeometry

/-! Local deformation of a filled collar with a pointwise fixed inner block. -/

set_option autoImplicit false
open Set Metric
open scoped Classical NNReal
noncomputable section

namespace RitzMain.Geometry.Collar
open RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement

variable {d : ℕ}

/-- Physical data of a successful perturbation of a fixed collar template.
The map is global and its affine restrictions and metric bounds refer to the
literal actual cells. The inner block is fixed pointwise. -/
structure FixedCoreHostDeformation (R K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (b b' : AffineBasis (Fin (d + 1)) ℝ (E d)) where
  homeo : E d ≃ₜ E d
  faceAffine : IsFaceAffine R homeo
  forwardLip : LipschitzWith (1 + 1 / 2 : ℝ≥0) homeo
  inverseLip : LipschitzWith (2 : ℝ≥0) homeo.symm
  movesOuter : ∀ i, homeo (b i) = b' i
  fixesOther : ∀ s ∈ R.faces, ∀ x ∈ s, x ∉ range b → homeo x = x
  fixesCore : EqOn homeo id K.space
  imageHull : homeo '' affineBasisHull b = affineBasisHull b'
  outer : restrictComplex (piecewiseAffineComplexImage R homeo homeo.injective faceAffine)
    (frontier (affineBasisHull b')) = simplexBoundaryComplex b'
  cellBounds : ∀ s ∈ R.faces,
    Metric.diam (convexHull ℝ (s : Set (E d))) / 2 ≤
      Metric.diam (convexHull ℝ (s.image homeo : Set (E d))) ∧
    Metric.diam (convexHull ℝ (s.image homeo : Set (E d))) ≤
      (3 / 2 : ℝ) * Metric.diam (convexHull ℝ (s : Set (E d))) ∧
    physicalInradius (convexHull ℝ (s : Set (E d))) / 2 ≤
      physicalInradius (convexHull ℝ (s.image homeo : Set (E d)))

namespace FixedCoreHostDeformation

variable {R K : _root_.Geometry.SimplicialComplex ℝ (E d)}
variable {b b' : AffineBasis (Fin (d + 1)) ℝ (E d)}

def image (F : FixedCoreHostDeformation R K b b') :
    _root_.Geometry.SimplicialComplex ℝ (E d) :=
  piecewiseAffineComplexImage R F.homeo F.homeo.injective F.faceAffine

theorem image_space (F : FixedCoreHostDeformation R K b b')
    (hR : R.space = affineBasisHull b) : F.image.space = affineBasisHull b' := by
  rw [image, piecewiseAffineComplexImage_space, hR, F.imageHull]

theorem image_finite_faces (F : FixedCoreHostDeformation R K b b')
    (hR : R.faces.Finite) : F.image.faces.Finite :=
  piecewiseAffineComplexImage_finite_faces R _ _ _ hR

theorem image_restrict_core (F : FixedCoreHostDeformation R K b b')
    (hK : restrictComplex R K.space = K) : restrictComplex F.image K.space = K := by
  have himage := restrictComplex_piecewiseAffineComplexImage R F.homeo F.homeo.injective
    F.faceAffine K.space
  rw [F.fixesCore.image_eq_self] at himage
  rw [image, himage]
  have himageFace (s : Finset (E d)) (hs : s ∈ K.faces) : s.image F.homeo = s := by
    have hf (x : E d) (hx : x ∈ s) : F.homeo x = x :=
      F.fixesCore (K.convexHull_subset_space hs (subset_convexHull ℝ _ hx))
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      rwa [hf y hy]
    · intro hx
      exact Finset.mem_image.mpr ⟨x, hx, hf x hx⟩
  apply _root_.Geometry.SimplicialComplex.ext
  change (fun s : Finset (E d) => s.image F.homeo) '' (restrictComplex R K.space).faces = K.faces
  rw [hK]
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    change s.image F.homeo ∈ K.faces
    rw [himageFace s hs]
    exact hs
  · intro ht
    exact ⟨t, ht, himageFace t ht⟩

end FixedCoreHostDeformation

set_option maxHeartbeats 1000000 in
/-- One perturbation radius works for every nearby basis that contains the
same marked interior point. Only original outer vertices move. -/
theorem exists_fixedCoreHostDeformation [NeZero d]
    (R K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (b : AffineBasis (Fin (d + 1)) ℝ (E d))
    (hRspace : R.space = affineBasisHull b) (hRfinite : R.faces.Finite)
    (hOuter : restrictComplex R (frontier (affineBasisHull b)) = simplexBoundaryComplex b)
    (hK : K ≤ R) (hKinside : K.space ⊆ interior (affineBasisHull b))
    {z : E d} (hz : z ∈ K.space) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ b' : AffineBasis (Fin (d + 1)) ℝ (E d),
      (∀ i, ‖b' i - b i‖ ≤ ε) → z ∈ interior (affineBasisHull b') →
      Nonempty (FixedCoreHostDeformation R K b b') := by
  obtain ⟨ε, hε, hpert⟩ := exists_small_ambient_nodal_displacement R hRfinite b hRspace
  refine ⟨ε, hε, ?_⟩
  intro b' hclose hz'
  obtain ⟨e, he, hvertex, ha⟩ := hpert b' hclose
  obtain ⟨f, hf, hLip, hInv⟩ := exists_halfLipschitz_ambientHomeomorph he
  have hfaffine : IsFaceAffine R f := by
    apply isFaceAffine_of_topCells R hRfinite b hRspace f.injective
    intro s
    obtain ⟨a, has⟩ := ha s
    refine ⟨AffineMap.id ℝ (E d) + a, ?_⟩
    intro x hx
    rw [hf, has hx]
    rfl
  have hRvertex : ∀ s ∈ R.faces, ∀ x ∈ s,
      e x = ∑ i, if x = b i then b' i - b i else 0 := by
    intro s hs x hx
    have hdense : R.space ⊆ closure (interior R.space) := by
      rw [hRspace]
      exact affineBasisHull_subset_closure_interior b
    obtain ⟨t, ht, hst, hcard⟩ :=
      finite_complex_face_contained_full_face_of_dense_space_basis b R hRfinite hdense hs
    exact hvertex ⟨t, ht, hcard⟩ x (hst hx)
  have hOther : ∀ s ∈ R.faces, ∀ x ∈ s, x ∉ range b → f x = x := by
    intro s hs x hx hxb
    rw [hf, hRvertex s hs x hx]
    have hne (i : Fin (d + 1)) : x ≠ b i := fun h => hxb ⟨i, h.symm⟩
    simp only [hne, if_false, Finset.sum_const_zero, add_zero]
  have hOuterMoves (i : Fin (d + 1)) : f (b i) = b' i := by
    have hsing : ({b i} : Finset (E d)) ∈ R.faces := by
      have hface := simplexBasis_singleton_boundaryFace b i
      rw [← hOuter] at hface
      exact hface.1
    rw [hf, hRvertex _ hsing _ (Finset.mem_singleton_self _)]
    simp only [b.ind.injective.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    abel
  have hfixed : EqOn f id K.space := by
    apply (hfaffine.mono hK).eqOn_id_of_eqOn_vertices
    intro s hs x hx
    apply hOther s (hK hs) x hx
    rintro ⟨i, rfl⟩
    have hbi : b i ∈ interior (affineBasisHull b) :=
      hKinside (K.convexHull_subset_space hs (subset_convexHull ℝ _ hx))
    exact (simplexBasis_vertex_frontier b i).2 hbi
  have hznew : f z ∈ interior (affineBasisHull b') := by rw [hfixed hz]; exact hz'
  obtain ⟨hImage, hNewBoundary⟩ := piecewiseAffineHost_image_and_boundary R b b'
    hOuter f hfaffine hOuterMoves ⟨z, hKinside hz, hznew⟩
  refine ⟨⟨f, hfaffine, hLip, hInv, hOuterMoves, hOther, hfixed, hImage, hNewBoundary, ?_⟩⟩
  intro s hs
  rw [hfaffine.hull_image hs]
  have hsne : (convexHull ℝ (s : Set (E d))).Nonempty := by
    obtain ⟨x, hx⟩ := _root_.Geometry.SimplicialComplex.nonempty_of_mem_faces hs
    exact ⟨x, subset_convexHull ℝ _ hx⟩
  exact host_perturbation_diam_inradius f hLip hInv hsne (s.finite_toSet.isCompact_convexHull ℝ).isBounded

end RitzMain.Geometry.Collar
