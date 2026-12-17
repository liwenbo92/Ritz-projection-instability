import RitzMain.Realization.FixedCoreHostPerturbation
import RitzMain.Geometry.SharedBoundarySeedFamily

/-! The actual collar and the prescribed inner trace survive the deformation. -/

set_option autoImplicit false
open Set Metric
open scoped Classical Pointwise
noncomputable section

namespace RitzMain.Geometry.Collar
open RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement

variable {d : ℕ}

/-- A finite reference collar together with one filled template for defining
the ambient deformation. Later fillings are specified through the same inner
endpoint. -/
structure FilledHostCollar (D B : _root_.Geometry.SimplicialComplex ℝ (E d))
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) where
  collar : _root_.Geometry.SimplicialComplex ℝ (E d)
  filled : _root_.Geometry.SimplicialComplex ℝ (E d)
  collarSpace : collar.space = affineBasisHull b \ interior D.space
  filledSpace : filled.space = affineBasisHull b
  collarFinite : collar.faces.Finite
  filledFinite : filled.faces.Finite
  collarLe : collar ≤ filled
  coreLe : D ≤ filled
  inner : restrictComplex collar (frontier D.space) = B
  outer : restrictComplex collar (frontier (affineBasisHull b)) = simplexBoundaryComplex b
  filledOuter : restrictComplex filled (frontier (affineBasisHull b)) = simplexBoundaryComplex b
  coreInside : D.space ⊆ interior (affineBasisHull b)
  coreRestrict : restrictComplex filled D.space = D
  filledFaces : filled.faces = D.faces ∪ collar.faces

/-- The actual double-buffer construction supplies the filled template at
any positive scale satisfying the common interior fit. -/
theorem exists_filledHostCollar_at_scale [NeZero d]
    (Vp : Finset (E d)) (b : AffineBasis (Fin (d + 1)) ℝ (E d))
    (h0p : (0 : E d) ∈ interior (convexHull ℝ (Vp : Set (E d))))
    (h0b : (0 : E d) ∈ interior (affineBasisHull b))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hfit : (2 : ℝ) • convexHull ℝ (scaledPolytopeVertices ρ Vp : Set (E d)) ⊆
      interior ((1 / 2 : ℝ) • affineBasisHull b))
    (D B : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hDspace : D.space = convexHull ℝ (Vp : Set (E d))) (hDfinite : D.faces.Finite)
    (hBspace : B.space = frontier (convexHull ℝ (Vp : Set (E d))))
    (hBfinite : B.faces.Finite) (hBD : B ≤ D)
    (hsub : ∀ s ∈ B.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (Vp : Set (E d))),
      (s : Set (E d)) ⊆ G) :
    Nonempty (FilledHostCollar (scalarBoundaryComplex D ρ hρ.ne')
      (scalarBoundaryComplex B ρ hρ.ne') b) := by
  let Vq := basisCellVertices b
  let P := convexHull ℝ (scaledPolytopeVertices ρ Vp : Set (E d))
  have hQ : convexHull ℝ (Vq : Set (E d)) = affineBasisHull b := by
    rw [show (Vq : Set (E d)) = range b from coe_basisCellVertices b]
    rfl
  have h0q : (0 : E d) ∈ interior (convexHull ℝ (Vq : Set (E d))) := hQ ▸ h0b
  have hfit' : (2 : ℝ) • P ⊆ interior ((1 / 2 : ℝ) • convexHull ℝ (Vq : Set (E d))) := by
    rw [hQ]
    exact hfit
  have h0ρ : (0 : E d) ∈ interior P := zero_mem_interior_scaledPolytopeHull Vp h0p ρ hρ.ne'
  have hBP := scalarBoundaryComplex_space_frontier B Vp hBspace ρ hρ.ne'
  have hDρ : (scalarBoundaryComplex D ρ hρ.ne').space = P := by
    change (scalarBoundaryComplex D ρ hρ.ne').space = convexHull ℝ (scaledPolytopeVertices ρ Vp : Set (E d))
    rw [scalarBoundaryComplex_space, hDspace, convexHull_scaledPolytopeVertices]
  have hBout : (simplexBoundaryComplex b).space = frontier (convexHull ℝ (Vq : Set (E d))) := by
    rw [hQ, simplexBoundaryComplex_space]
    rfl
  obtain ⟨C, hCspace, hCfinite, hInner, hOuter, _hInC, _hOutC, _hVi, _hVo⟩ :=
    exists_polytope_double_buffer (scaledPolytopeVertices ρ Vp) Vq h0ρ h0q hfit'
      (scalarBoundaryComplex B ρ hρ.ne') (simplexBoundaryComplex b) hBP hBout
      (scalarBoundaryComplex_finite_faces B ρ hρ.ne' hBfinite) (simplexBoundaryComplex_finite_faces b)
      (scalarBoundaryComplex_faces_subordinate B Vp hsub ρ hρ.ne')
      (fun s hs => hQ.symm ▸ simplexBoundaryComplex_faces_subordinate b hs)
  obtain ⟨R, hRspace, hRfinite, hCR, hDR, hFaces, hCore, hRout⟩ :=
    exists_filling_for_shared_boundary_collar Vp Vq h0p h0q ρ hρ hfit'
      B (simplexBoundaryComplex b) C hBspace hCspace hCfinite hInner hOuter D hDspace hDfinite hBD
  have hInside : P ⊆ interior (affineBasisHull b) := by
    intro x hx
    apply half_smul_subset_interior (convex_convexHull ℝ (range b)) h0b
    exact interior_subset (hfit
      (self_subset_two_smul (convex_convexHull ℝ _) (interior_subset h0ρ) hx))
  dsimp only [P] at hDρ hInside
  rw [hQ, ← hDρ] at hCspace
  rw [hQ] at hRspace hOuter hRout
  rw [← hDρ] at hInner hCore hInside
  exact ⟨⟨C, R, hCspace, hRspace, hCfinite, hRfinite, hCR, hDR, hInner, hOuter, hRout,
    hInside, hCore, hFaces⟩⟩

theorem Finset_image_eq_self_of_eqOn_id {f : E d → E d} (s : Finset (E d))
    (hf : EqOn f id (s : Set (E d))) : s.image f = s := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    rw [hf hy]
    exact hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x, hx, hf hx⟩

theorem faces_image_eq_of_eqOn_id (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    {f : E d → E d} (hf : EqOn f id R.space) :
    (fun s : Finset (E d) => s.image f) '' R.faces = R.faces := by
  have hh (s : Finset (E d)) (hs : s ∈ R.faces) : s.image f = s :=
    Finset_image_eq_self_of_eqOn_id s (fun x hx => hf (R.convexHull_subset_space hs (subset_convexHull ℝ _ hx)))
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    change t.image f ∈ _
    rwa [hh t ht]
  · intro hs
    exact ⟨s, hs, hh s hs⟩

theorem restrictComplex_piecewiseAffineComplexImage_of_eqOn_id
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (f : E d → E d)
    (hf : Function.Injective f) (ha : IsFaceAffine R f) {S : Set (E d)}
    (hfix : EqOn f id S) :
    restrictComplex (piecewiseAffineComplexImage R f hf ha) S = restrictComplex R S := by
  rw [← hfix.image_eq_self, restrictComplex_piecewiseAffineComplexImage]
  rw [hfix.image_eq_self]
  apply _root_.Geometry.SimplicialComplex.ext
  change (fun s : Finset (E d) => s.image f) '' (restrictComplex R S).faces = (restrictComplex R S).faces
  have hh (s : Finset (E d)) (hs : s ∈ (restrictComplex R S).faces) : s.image f = s :=
    Finset_image_eq_self_of_eqOn_id s (hfix.mono hs.2)
  ext s
  constructor
  · rintro ⟨t, ht, rfl⟩
    change t.image f ∈ _
    rwa [hh t ht]
  · intro hs
    exact ⟨s, hs, hh s hs⟩

namespace FilledHostCollar

variable {D B : _root_.Geometry.SimplicialComplex ℝ (E d)}
variable {b b' : AffineBasis (Fin (d + 1)) ℝ (E d)}

/-- Transport the actual finite collar. Both endpoints and the inner block
have the stated literal restrictions after transport. -/
def transport (T : FilledHostCollar D B b)
    (F : FixedCoreHostDeformation T.filled D b b') (hclosed : IsClosed D.space) :
    FilledHostCollar D B b' := by
  let C' := piecewiseAffineComplexImage T.collar F.homeo F.homeo.injective (F.faceAffine.mono T.collarLe)
  have hfront : F.homeo '' frontier (affineBasisHull b) = frontier (affineBasisHull b') := by
    rw [F.homeo.image_frontier, F.imageHull]
  have hfixInterior : F.homeo '' interior D.space = interior D.space :=
    (F.fixesCore.mono interior_subset).image_eq_self
  have hfixFrontier : EqOn F.homeo id (frontier D.space) := by
    apply F.fixesCore.mono
    exact frontier_subset_closure.trans hclosed.closure_eq.subset
  have hCspace : C'.space = affineBasisHull b' \ interior D.space := by
    rw [piecewiseAffineComplexImage_space, T.collarSpace, Set.image_sdiff F.homeo.injective,
      F.imageHull, hfixInterior]
  have hinner : restrictComplex C' (frontier D.space) = B := by
    rw [restrictComplex_piecewiseAffineComplexImage_of_eqOn_id _ _ _ _ hfixFrontier, T.inner]
  have houter : restrictComplex C' (frontier (affineBasisHull b')) = simplexBoundaryComplex b' := by
    rw [← hfront, restrictComplex_piecewiseAffineComplexImage]
    apply _root_.Geometry.SimplicialComplex.ext
    change (fun s : Finset (E d) => s.image F.homeo) '' (restrictComplex T.collar _).faces = _
    rw [T.outer]
    exact simplexBoundaryFaces_image b b' F.homeo F.movesOuter
  have hcore : restrictComplex F.image D.space = D := F.image_restrict_core T.coreRestrict
  have hDle : D ≤ F.image := by
    intro s hs
    rw [← hcore] at hs
    exact hs.1
  have hInside : D.space ⊆ interior (affineBasisHull b') := by
    intro x hx
    rw [← F.imageHull, ← F.homeo.image_interior]
    exact ⟨x, T.coreInside hx, F.fixesCore hx⟩
  have hFaces : F.image.faces = D.faces ∪ C'.faces := by
    change (fun s : Finset (E d) => s.image F.homeo) '' T.filled.faces =
      D.faces ∪ (fun s : Finset (E d) => s.image F.homeo) '' T.collar.faces
    rw [T.filledFaces, image_union, faces_image_eq_of_eqOn_id D F.fixesCore]
  exact ⟨C', F.image, hCspace, F.image_space T.filledSpace,
    piecewiseAffineComplexImage_finite_faces _ _ _ _ T.collarFinite, F.image_finite_faces T.filledFinite,
    piecewiseAffineComplexImage_mono T.collarLe F.homeo.injective F.faceAffine, hDle,
    hinner, houter, F.outer, hInside, hcore, hFaces⟩

end FilledHostCollar

end RitzMain.Geometry.Collar
