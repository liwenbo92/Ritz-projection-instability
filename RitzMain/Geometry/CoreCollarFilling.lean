import RitzMain.Geometry.ConeSimplicialComplex
import RitzMain.Geometry.CommonSubcomplexGluing
import RitzMain.Geometry.CollarLayerGeometry

/-!
An actual core filling and its compatible join with an actual collar.
The core is constructed by coning the given original boundary triangulation.
The common-subcomplex compatibility of a core and collar is derived from
their spaces and literal boundary restrictions. The constructive endpoint
does not take a core filler or cross-simplex compatibility as an input.
-/

set_option autoImplicit false
open Set
open scoped Classical

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def polytopeCoreFiller (Vp : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (Kp : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : boundaryFacesSubordinate (convexHull ℝ (Vp : Set E)) Kp) :
    _root_.Geometry.SimplicialComplex ℝ E :=
  coneComplex (convex_convexHull ℝ _) h0 Kp hsub

theorem polytopeCoreFiller_space (Vp : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (Kp : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : boundaryFacesSubordinate (convexHull ℝ (Vp : Set E)) Kp)
    (hspace : Kp.space = frontier (convexHull ℝ (Vp : Set E))) :
    (polytopeCoreFiller Vp h0 Kp hsub).space = convexHull ℝ (Vp : Set E) :=
  coneComplex_space_eq_body (convex_convexHull ℝ _) (Vp.finite_toSet.isCompact_convexHull ℝ)
    h0 Kp hsub hspace

theorem polytopeCoreFiller_finite_faces (Vp : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (Kp : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : boundaryFacesSubordinate (convexHull ℝ (Vp : Set E)) Kp)
    (hfinite : Kp.faces.Finite) : (polytopeCoreFiller Vp h0 Kp hsub).faces.Finite :=
  coneComplex_finite_faces _ _ _ _ hfinite

theorem polytopeCoreFiller_contains_boundary (Vp : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (Kp : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : boundaryFacesSubordinate (convexHull ℝ (Vp : Set E)) Kp) :
    Kp ≤ polytopeCoreFiller Vp h0 Kp hsub :=
  fun _ hs => coneComplex_contains_base _ _ _ _ hs

theorem polytopeCoreFiller_boundary_faces_iff (Vp : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (Kp : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : boundaryFacesSubordinate (convexHull ℝ (Vp : Set E)) Kp) (s : Finset E) :
    (s ∈ (polytopeCoreFiller Vp h0 Kp hsub).faces ∧
      (s : Set E) ⊆ frontier (convexHull ℝ (Vp : Set E))) ↔ s ∈ Kp.faces :=
  coneComplex_boundary_faces_iff _ _ _ _ s

theorem polytopeCoreFiller_restrict_boundary (Vp : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (Kp : _root_.Geometry.SimplicialComplex ℝ E)
    (hsub : boundaryFacesSubordinate (convexHull ℝ (Vp : Set E)) Kp) :
    restrictComplex (polytopeCoreFiller Vp h0 Kp hsub)
      (frontier (convexHull ℝ (Vp : Set E))) = Kp := by
  ext s
  exact polytopeCoreFiller_boundary_faces_iff Vp h0 Kp hsub s

/-- The entire geometric overlap is covered by the common boundary complex;
this is derived from the actual spaces rather than assumed compatibility. -/
theorem coreCollar_space_overlap (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = P) (hCspace : C.space = Q \ interior P)
    (hBspace : B.space = frontier P) : D.space ∩ C.space ⊆ B.space := by
  rintro x ⟨hxD, hxC⟩
  rw [hDspace] at hxD
  rw [hCspace] at hxC
  rw [hBspace]
  exact ⟨subset_closure hxD, hxC.2⟩

/-- Generic gluing also remains usable for a separately constructed actual
unstable core. Cross-simplex compatibility is proved by the common trace. -/
def joinCoreCollar (P Q : Set E) (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = P) (hCspace : C.space = Q \ interior P)
    (hBspace : B.space = frontier P)
    (hDrestrict : restrictComplex D (frontier P) = B)
    (hCrestrict : restrictComplex C (frontier P) = B) :
    _root_.Geometry.SimplicialComplex ℝ E :=
  commonSubcomplexJoin D C B
    (le_of_restrictComplex_eq D B (frontier P) hDrestrict)
    (le_of_restrictComplex_eq C B (frontier P) hCrestrict)
    (coreCollar_space_overlap P Q D C B hDspace hCspace hBspace)

theorem joinCoreCollar_mem_faces (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = P) (hCspace : C.space = Q \ interior P)
    (hBspace : B.space = frontier P)
    (hDrestrict : restrictComplex D (frontier P) = B)
    (hCrestrict : restrictComplex C (frontier P) = B) (s : Finset E) :
    s ∈ (joinCoreCollar P Q D C B hDspace hCspace hBspace hDrestrict hCrestrict).faces ↔
      s ∈ D.faces ∨ s ∈ C.faces := Iff.rfl

theorem joinCoreCollar_contains_core (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = P) (hCspace : C.space = Q \ interior P)
    (hBspace : B.space = frontier P)
    (hDrestrict : restrictComplex D (frontier P) = B)
    (hCrestrict : restrictComplex C (frontier P) = B) :
    D ≤ joinCoreCollar P Q D C B hDspace hCspace hBspace hDrestrict hCrestrict :=
  fun _ hs => Or.inl hs

theorem joinCoreCollar_contains_collar (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = P) (hCspace : C.space = Q \ interior P)
    (hBspace : B.space = frontier P)
    (hDrestrict : restrictComplex D (frontier P) = B)
    (hCrestrict : restrictComplex C (frontier P) = B) :
    C ≤ joinCoreCollar P Q D C B hDspace hCspace hBspace hDrestrict hCrestrict :=
  fun _ hs => Or.inr hs

theorem joinCoreCollar_finite_faces (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = P) (hCspace : C.space = Q \ interior P)
    (hBspace : B.space = frontier P)
    (hDrestrict : restrictComplex D (frontier P) = B)
    (hCrestrict : restrictComplex C (frontier P) = B)
    (hDfinite : D.faces.Finite) (hCfinite : C.faces.Finite) :
    (joinCoreCollar P Q D C B hDspace hCspace hBspace hDrestrict hCrestrict).faces.Finite :=
  commonSubcomplexJoin_finite_faces _ _ _ _ _ _ hDfinite hCfinite

theorem joinCoreCollar_space (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = P) (hCspace : C.space = Q \ interior P)
    (hBspace : B.space = frontier P)
    (hDrestrict : restrictComplex D (frontier P) = B)
    (hCrestrict : restrictComplex C (frontier P) = B)
    (hfit : P ⊆ interior Q) :
    (joinCoreCollar P Q D C B hDspace hCspace hBspace hDrestrict hCrestrict).space = Q := by
  rw [joinCoreCollar, commonSubcomplexJoin_space, hDspace, hCspace]
  apply Subset.antisymm
  · rintro x (hxP | hxC)
    · exact interior_subset (hfit hxP)
    · exact hxC.1
  · intro x hxQ
    by_cases hxP : x ∈ P
    · exact Or.inl hxP
    · exact Or.inr ⟨hxQ, fun hxi => hxP (interior_subset hxi)⟩

/-- A geometric set disjoint from the entire core receives no additional
faces when the core is joined to the collar. -/
theorem joinCoreCollar_restrict_of_disjoint (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = P) (hCspace : C.space = Q \ interior P)
    (hBspace : B.space = frontier P)
    (hDrestrict : restrictComplex D (frontier P) = B)
    (hCrestrict : restrictComplex C (frontier P) = B)
    {S : Set E} (hdisjoint : Disjoint P S) :
    restrictComplex (joinCoreCollar P Q D C B hDspace hCspace hBspace hDrestrict hCrestrict) S =
      restrictComplex C S := by
  ext s
  constructor
  · rintro ⟨hs, hsS⟩
    rcases hs with hsD | hsC
    · obtain ⟨x, hx⟩ := D.nonempty_of_mem_faces hsD
      have hxP : x ∈ P := by
        rw [← hDspace]
        exact _root_.Geometry.SimplicialComplex.subset_space hsD hx
      exact False.elim (Set.disjoint_left.mp hdisjoint hxP (hsS hx))
    · exact ⟨hsC, hsS⟩
  · rintro ⟨hsC, hsS⟩
    exact ⟨Or.inr hsC, hsS⟩

theorem joinCoreCollar_restrict_outer (P Q : Set E)
    (D C B Kq : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = P) (hCspace : C.space = Q \ interior P)
    (hBspace : B.space = frontier P)
    (hDrestrict : restrictComplex D (frontier P) = B)
    (hCrestrict : restrictComplex C (frontier P) = B)
    (hfit : P ⊆ interior Q) (houter : restrictComplex C (frontier Q) = Kq) :
    restrictComplex (joinCoreCollar P Q D C B hDspace hCspace hBspace hDrestrict hCrestrict)
      (frontier Q) = Kq := by
  calc
    _ = restrictComplex C (frontier Q) :=
      joinCoreCollar_restrict_of_disjoint P Q D C B hDspace hCspace hBspace hDrestrict hCrestrict
        (disjoint_frontier_of_subset_interior hfit)
    _ = Kq := houter

/-- The finite core filler is constructed from the actual original seed
boundary before it is joined to the supplied actual collar. -/
theorem exists_core_collar_filling (Vp : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (Kp : _root_.Geometry.SimplicialComplex ℝ E)
    (hKpspace : Kp.space = frontier (convexHull ℝ (Vp : Set E)))
    (hKpfinite : Kp.faces.Finite)
    (hsub : boundaryFacesSubordinate (convexHull ℝ (Vp : Set E)) Kp)
    (Q : Set E) (C Kq : _root_.Geometry.SimplicialComplex ℝ E)
    (hCspace : C.space = Q \ interior (convexHull ℝ (Vp : Set E)))
    (hCfinite : C.faces.Finite)
    (hinner : restrictComplex C (frontier (convexHull ℝ (Vp : Set E))) = Kp)
    (houter : restrictComplex C (frontier Q) = Kq)
    (hfit : convexHull ℝ (Vp : Set E) ⊆ interior Q) :
    ∃ R : _root_.Geometry.SimplicialComplex ℝ E,
      R.space = Q ∧ R.faces.Finite ∧ C ≤ R ∧
      polytopeCoreFiller Vp h0 Kp hsub ≤ R ∧ restrictComplex R (frontier Q) = Kq := by
  let D := polytopeCoreFiller Vp h0 Kp hsub
  have hDspace : D.space = convexHull ℝ (Vp : Set E) :=
    polytopeCoreFiller_space Vp h0 Kp hsub hKpspace
  have hDrestrict : restrictComplex D (frontier (convexHull ℝ (Vp : Set E))) = Kp :=
    polytopeCoreFiller_restrict_boundary Vp h0 Kp hsub
  let R := joinCoreCollar (convexHull ℝ (Vp : Set E)) Q D C Kp
    hDspace hCspace hKpspace hDrestrict hinner
  exact ⟨R, joinCoreCollar_space _ _ _ _ _ _ _ _ _ _ hfit,
    joinCoreCollar_finite_faces _ _ _ _ _ _ _ _ _ _
      (polytopeCoreFiller_finite_faces Vp h0 Kp hsub hKpfinite) hCfinite,
    joinCoreCollar_contains_collar _ _ _ _ _ _ _ _ _ _,
    joinCoreCollar_contains_core _ _ _ _ _ _ _ _ _ _,
    joinCoreCollar_restrict_outer _ _ _ _ _ _ _ _ _ _ _ hfit houter⟩

end
end RitzMain.Geometry.Collar
