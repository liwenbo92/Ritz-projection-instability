import RitzMain.Geometry.PolytopeDoubleBuffer
import RitzMain.Geometry.SimilarityBoundaryTransport
import RitzMain.Geometry.CoreCollarFilling

/-!
An actual positive seed scale is chosen before constructing the double
buffer. The filling endpoint retains the entire supplied seed complex under
that scalar similarity, rather than replacing its interior triangulation.
The finite complexes, boundary traces and cross-layer compatibility are all
constructed. The outer original boundary remains literal.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Joining the collar retains the exact induced complex on the entire
closed seed body, not just its original faces as a subcomplex. -/
theorem joinCoreCollar_restrict_core (P Q : Set E)
    (D C B : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = P) (hCspace : C.space = Q \ interior P)
    (hBspace : B.space = frontier P)
    (hDrestrict : restrictComplex D (frontier P) = B)
    (hCrestrict : restrictComplex C (frontier P) = B) :
    restrictComplex (joinCoreCollar P Q D C B hDspace hCspace hBspace hDrestrict hCrestrict) P = D := by
  ext s
  constructor
  · rintro ⟨hsD | hsC, hsP⟩
    · exact hsD
    · have hsFront : (s : Set E) ⊆ frontier P := by
        intro x hx
        have hxC := C.subset_space hsC hx
        rw [hCspace] at hxC
        exact ⟨subset_closure (hsP hx), hxC.2⟩
      have hsB : s ∈ B.faces := by
        rw [← hCrestrict]
        exact ⟨hsC, hsFront⟩
      exact le_of_restrictComplex_eq D B _ hDrestrict hsB
  · intro hsD
    refine ⟨Or.inl hsD, ?_⟩
    intro x hx
    rw [← hDspace]
    exact D.subset_space hsD hx

/-- The seed scale precedes every prescribed boundary complex. It depends
on the two original finite hulls, before later mesh or data parameters. -/
theorem exists_uniform_fitted_seed_collar [FiniteDimensional ℝ E]
    (Vp Vq : Finset E)
    (h0p : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (h0q : (0 : E) ∈ interior (convexHull ℝ (Vq : Set E))) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ),
      ((2 : ℝ) • convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E) ⊆
        interior ((1 / 2 : ℝ) • convexHull ℝ (Vq : Set E))) ∧
      ∀ (Kp Kq : _root_.Geometry.SimplicialComplex ℝ E),
        Kp.space = frontier (convexHull ℝ (Vp : Set E)) →
        Kq.space = frontier (convexHull ℝ (Vq : Set E)) →
        Kp.faces.Finite → Kq.faces.Finite →
        (∀ s ∈ Kp.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (Vp : Set E)),
          (s : Set E) ⊆ G) →
        (∀ s ∈ Kq.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (Vq : Set E)),
          (s : Set E) ⊆ G) →
        ∃ C : _root_.Geometry.SimplicialComplex ℝ E,
          C.space = convexHull ℝ (Vq : Set E) \
            interior (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)) ∧ C.faces.Finite ∧
          restrictComplex C (frontier (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E))) =
            scalarBoundaryComplex Kp ρ hρ.ne' ∧
          restrictComplex C (frontier (convexHull ℝ (Vq : Set E))) = Kq ∧
          scalarBoundaryComplex Kp ρ hρ.ne' ≤ C ∧ Kq ≤ C := by
  obtain ⟨ρ, hρ, _hHull, h0ρ, hfit⟩ := exists_actual_scaled_seed_fit Vp Vq h0p h0q
  refine ⟨ρ, hρ, hfit, ?_⟩
  intro Kp Kq hKpspace hKqspace hKp hKq hsubp hsubq
  obtain ⟨C, hCspace, hCfinite, hinner, houter, hKpC, hKqC, _hvi, _hvo⟩ :=
    exists_polytope_double_buffer (scaledPolytopeVertices ρ Vp) Vq h0ρ h0q hfit
      (scalarBoundaryComplex Kp ρ hρ.ne') Kq
      (scalarBoundaryComplex_space_frontier Kp Vp hKpspace ρ hρ.ne') hKqspace
      (scalarBoundaryComplex_finite_faces Kp ρ hρ.ne' hKp) hKq
      (scalarBoundaryComplex_faces_subordinate Kp Vp hsubp ρ hρ.ne') hsubq
  exact ⟨C, hCspace, hCfinite, hinner, houter, hKpC, hKqC⟩

theorem exists_fitted_seed_collar [FiniteDimensional ℝ E]
    (Vp Vq : Finset E)
    (h0p : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (h0q : (0 : E) ∈ interior (convexHull ℝ (Vq : Set E)))
    (Kp Kq : _root_.Geometry.SimplicialComplex ℝ E)
    (hKpspace : Kp.space = frontier (convexHull ℝ (Vp : Set E)))
    (hKqspace : Kq.space = frontier (convexHull ℝ (Vq : Set E)))
    (hKp : Kp.faces.Finite) (hKq : Kq.faces.Finite)
    (hsubp : ∀ s ∈ Kp.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (Vp : Set E)),
      (s : Set E) ⊆ G)
    (hsubq : ∀ s ∈ Kq.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (Vq : Set E)),
      (s : Set E) ⊆ G) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ) (C : _root_.Geometry.SimplicialComplex ℝ E),
      (2 : ℝ) • convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E) ⊆
        interior ((1 / 2 : ℝ) • convexHull ℝ (Vq : Set E)) ∧
      C.space = convexHull ℝ (Vq : Set E) \
        interior (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)) ∧ C.faces.Finite ∧
      restrictComplex C (frontier (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E))) =
        scalarBoundaryComplex Kp ρ hρ.ne' ∧
      restrictComplex C (frontier (convexHull ℝ (Vq : Set E))) = Kq ∧
      scalarBoundaryComplex Kp ρ hρ.ne' ≤ C ∧ Kq ≤ C := by
  obtain ⟨ρ, hρ, _hHull, h0ρ, hfit⟩ := exists_actual_scaled_seed_fit Vp Vq h0p h0q
  obtain ⟨C, hCspace, hCfinite, hinner, houter, hKpC, hKqC, _hvi, _hvo⟩ :=
    exists_polytope_double_buffer (scaledPolytopeVertices ρ Vp) Vq h0ρ h0q hfit
      (scalarBoundaryComplex Kp ρ hρ.ne') Kq
      (scalarBoundaryComplex_space_frontier Kp Vp hKpspace ρ hρ.ne') hKqspace
      (scalarBoundaryComplex_finite_faces Kp ρ hρ.ne' hKp) hKq
      (scalarBoundaryComplex_faces_subordinate Kp Vp hsubp ρ hρ.ne') hsubq
  exact ⟨ρ, hρ, C, hfit, hCspace, hCfinite, hinner, houter, hKpC, hKqC⟩

/-- The actual seed complex is kept in its entirety. Only a positive
scalar similarity is applied to it; the new simplices belong to the collar.
No local filling, seed fit, collar compatibility or matched trace is assumed. -/
theorem exists_seed_filling_at_scale [FiniteDimensional ℝ E]
    (Vp Vq : Finset E)
    (h0p : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (h0q : (0 : E) ∈ interior (convexHull ℝ (Vq : Set E)))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hfit : (2 : ℝ) • convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E) ⊆
      interior ((1 / 2 : ℝ) • convexHull ℝ (Vq : Set E)))
    (D Kp Kq : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = convexHull ℝ (Vp : Set E)) (hDfinite : D.faces.Finite)
    (hDboundary : restrictComplex D (frontier (convexHull ℝ (Vp : Set E))) = Kp)
    (hKpspace : Kp.space = frontier (convexHull ℝ (Vp : Set E)))
    (hKqspace : Kq.space = frontier (convexHull ℝ (Vq : Set E)))
    (hKp : Kp.faces.Finite) (hKq : Kq.faces.Finite)
    (hsubp : ∀ s ∈ Kp.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (Vp : Set E)),
      (s : Set E) ⊆ G)
    (hsubq : ∀ s ∈ Kq.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (Vq : Set E)),
      (s : Set E) ⊆ G) :
    ∃ R : _root_.Geometry.SimplicialComplex ℝ E,
      R.space = convexHull ℝ (Vq : Set E) ∧ R.faces.Finite ∧
      scalarBoundaryComplex D ρ hρ.ne' ≤ R ∧
      restrictComplex R (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)) =
        scalarBoundaryComplex D ρ hρ.ne' ∧
      restrictComplex R (frontier (convexHull ℝ (Vq : Set E))) = Kq := by
  classical
  have h0ρ : (0 : E) ∈ interior (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)) :=
    zero_mem_interior_scaledPolytopeHull Vp h0p ρ hρ.ne'
  obtain ⟨C, hCspace, hCfinite, hinner, houter, _hKpC, _hKqC, _hvi, _hvo⟩ :=
    exists_polytope_double_buffer (scaledPolytopeVertices ρ Vp) Vq h0ρ h0q hfit
      (scalarBoundaryComplex Kp ρ hρ.ne') Kq
      (scalarBoundaryComplex_space_frontier Kp Vp hKpspace ρ hρ.ne') hKqspace
      (scalarBoundaryComplex_finite_faces Kp ρ hρ.ne' hKp) hKq
      (scalarBoundaryComplex_faces_subordinate Kp Vp hsubp ρ hρ.ne') hsubq
  let P := convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)
  let Q := convexHull ℝ (Vq : Set E)
  let Dρ := scalarBoundaryComplex D ρ hρ.ne'
  let Bρ := scalarBoundaryComplex Kp ρ hρ.ne'
  have hDρspace : Dρ.space = P := by
    change (scalarBoundaryComplex D ρ hρ.ne').space =
      convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)
    rw [scalarBoundaryComplex_space, hDspace, convexHull_scaledPolytopeVertices]
  have hBρspace : Bρ.space = frontier P :=
    scalarBoundaryComplex_space_frontier Kp Vp hKpspace ρ hρ.ne'
  have hDρboundary : restrictComplex Dρ (frontier P) = Bρ := by
    rw [frontier_scaledPolytopeHull Vp ρ hρ.ne', scalarBoundaryComplex_restrict, hDboundary]
  have hPfit : P ⊆ interior Q := by
    intro x hx
    apply half_smul_subset_interior (convex_convexHull ℝ (Vq : Set E)) h0q
    exact interior_subset (hfit
      (self_subset_two_smul (convex_convexHull ℝ _) (interior_subset h0ρ) hx))
  let R := joinCoreCollar P Q Dρ C Bρ hDρspace hCspace hBρspace hDρboundary hinner
  refine ⟨R, ?_, ?_, ?_, ?_, ?_⟩
  · exact joinCoreCollar_space P Q Dρ C Bρ hDρspace hCspace hBρspace hDρboundary hinner hPfit
  · exact joinCoreCollar_finite_faces P Q Dρ C Bρ hDρspace hCspace hBρspace hDρboundary hinner
      (scalarBoundaryComplex_finite_faces D ρ hρ.ne' hDfinite) hCfinite
  · exact joinCoreCollar_contains_core P Q Dρ C Bρ hDρspace hCspace hBρspace hDρboundary hinner
  · exact joinCoreCollar_restrict_core P Q Dρ C Bρ hDρspace hCspace hBρspace hDρboundary hinner
  · exact joinCoreCollar_restrict_outer P Q Dρ C Bρ Kq
      hDρspace hCspace hBρspace hDρboundary hinner hPfit houter

/-- A single geometric scale works for every later actual seed complex,
its original boundary triangulation and the prescribed outer boundary. -/
theorem exists_uniform_fitted_seed_filling [FiniteDimensional ℝ E]
    (Vp Vq : Finset E)
    (h0p : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (h0q : (0 : E) ∈ interior (convexHull ℝ (Vq : Set E))) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ),
      ((2 : ℝ) • convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E) ⊆
        interior ((1 / 2 : ℝ) • convexHull ℝ (Vq : Set E))) ∧
      ∀ (D Kp Kq : _root_.Geometry.SimplicialComplex ℝ E),
        D.space = convexHull ℝ (Vp : Set E) → D.faces.Finite →
        restrictComplex D (frontier (convexHull ℝ (Vp : Set E))) = Kp →
        Kp.space = frontier (convexHull ℝ (Vp : Set E)) →
        Kq.space = frontier (convexHull ℝ (Vq : Set E)) →
        Kp.faces.Finite → Kq.faces.Finite →
        (∀ s ∈ Kp.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (Vp : Set E)),
          (s : Set E) ⊆ G) →
        (∀ s ∈ Kq.faces, ∃ G ∈ properSupportingFaces (convexHull ℝ (Vq : Set E)),
          (s : Set E) ⊆ G) →
        ∃ R : _root_.Geometry.SimplicialComplex ℝ E,
          R.space = convexHull ℝ (Vq : Set E) ∧ R.faces.Finite ∧
          scalarBoundaryComplex D ρ hρ.ne' ≤ R ∧
          restrictComplex R (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)) =
            scalarBoundaryComplex D ρ hρ.ne' ∧
          restrictComplex R (frontier (convexHull ℝ (Vq : Set E))) = Kq := by
  obtain ⟨ρ, hρ, _hHull, _h0ρ, hfit⟩ := exists_actual_scaled_seed_fit Vp Vq h0p h0q
  refine ⟨ρ, hρ, hfit, ?_⟩
  intro D Kp Kq hDspace hDfinite hDboundary hKpspace hKqspace hKp hKq hsubp hsubq
  exact exists_seed_filling_at_scale Vp Vq h0p h0q ρ hρ hfit D Kp Kq
    hDspace hDfinite hDboundary hKpspace hKqspace hKp hKq hsubp hsubq

end
end RitzMain.Geometry.Collar
