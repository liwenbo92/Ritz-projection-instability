import RitzMain.Geometry.FittedSeedCollar
import RitzMain.Geometry.CommonBoundarySeedGluing

/-!
One constructed collar for every later seed mesh with the fixed boundary.
The scale is chosen before the boundary complexes. Once those complexes are
fixed, the actual collar is constructed before any later seed complex D.
The actual boundary need only be a subcomplex of D. No induced-frontier equality
for D is required. Every D is then joined to that same collar, retaining the entire closed core
and the original outer boundary. No collar is reselected inside the D binder.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Join any later actual seed to a fixed actual collar. The constructive
family theorem below supplies this collar before the seed is introduced. -/
theorem exists_filling_for_shared_boundary_collar
    (Vp Vq : Finset E)
    (h0p : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (h0q : (0 : E) ∈ interior (convexHull ℝ (Vq : Set E)))
    (ρ : ℝ) (hρ : 0 < ρ)
    (hfit : (2 : ℝ) • convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E) ⊆
      interior ((1 / 2 : ℝ) • convexHull ℝ (Vq : Set E)))
    (Kp Kq C : _root_.Geometry.SimplicialComplex ℝ E)
    (hKpspace : Kp.space = frontier (convexHull ℝ (Vp : Set E)))
    (hCspace : C.space = convexHull ℝ (Vq : Set E) \
      interior (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)))
    (hCfinite : C.faces.Finite)
    (hinner : restrictComplex C (frontier (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E))) =
      scalarBoundaryComplex Kp ρ hρ.ne')
    (houter : restrictComplex C (frontier (convexHull ℝ (Vq : Set E))) = Kq)
    (D : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = convexHull ℝ (Vp : Set E)) (hDfinite : D.faces.Finite)
    (hBD : Kp ≤ D) :
    ∃ R : _root_.Geometry.SimplicialComplex ℝ E,
      R.space = convexHull ℝ (Vq : Set E) ∧ R.faces.Finite ∧ C ≤ R ∧
      scalarBoundaryComplex D ρ hρ.ne' ≤ R ∧
      R.faces = (scalarBoundaryComplex D ρ hρ.ne').faces ∪ C.faces ∧
      restrictComplex R (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)) =
        scalarBoundaryComplex D ρ hρ.ne' ∧
      restrictComplex R (frontier (convexHull ℝ (Vq : Set E))) = Kq := by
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
  have hBρDρ : Bρ ≤ Dρ := scalarBoundaryComplex_mono hBD ρ hρ.ne'
  have h0ρ : (0 : E) ∈ interior P := zero_mem_interior_scaledPolytopeHull Vp h0p ρ hρ.ne'
  have hPfit : P ⊆ interior Q := by
    intro x hx
    apply half_smul_subset_interior (convex_convexHull ℝ (Vq : Set E)) h0q
    exact interior_subset (hfit
      (self_subset_two_smul (convex_convexHull ℝ _) (interior_subset h0ρ) hx))
  let R := joinSeedWithCollar P Q Dρ C Bρ hDρspace hCspace hBρspace hBρDρ hinner
  exact ⟨R, joinSeedWithCollar_space _ _ _ _ _ _ _ _ _ _ (hPfit.trans interior_subset),
    joinSeedWithCollar_finite_faces _ _ _ _ _ _ _ _ _ _
      (scalarBoundaryComplex_finite_faces D ρ hρ.ne' hDfinite) hCfinite,
    joinSeedWithCollar_contains_collar _ _ _ _ _ _ _ _ _ _,
    joinSeedWithCollar_contains_core _ _ _ _ _ _ _ _ _ _, rfl,
    joinSeedWithCollar_restrict_core _ _ _ _ _ _ _ _ _ _,
    joinSeedWithCollar_restrict_outer _ _ _ _ _ _ _ _ _ _ _ hPfit houter⟩

/-- The exact order is: one scale, each fixed pair of original boundary
complexes, one constructed collar, then every later actual seed complex.
Thus varying seed depth with the same original boundary never reselects C. -/
theorem exists_uniform_shared_boundary_seed_family [FiniteDimensional ℝ E]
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
          scalarBoundaryComplex Kp ρ hρ.ne' ≤ C ∧ Kq ≤ C ∧
          ∀ D : _root_.Geometry.SimplicialComplex ℝ E,
            D.space = convexHull ℝ (Vp : Set E) → D.faces.Finite →
            Kp ≤ D →
            ∃ R : _root_.Geometry.SimplicialComplex ℝ E,
              R.space = convexHull ℝ (Vq : Set E) ∧ R.faces.Finite ∧ C ≤ R ∧
              scalarBoundaryComplex D ρ hρ.ne' ≤ R ∧
              R.faces = (scalarBoundaryComplex D ρ hρ.ne').faces ∪ C.faces ∧
              restrictComplex R (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)) =
                scalarBoundaryComplex D ρ hρ.ne' ∧
              restrictComplex R (frontier (convexHull ℝ (Vq : Set E))) = Kq := by
  obtain ⟨ρ, hρ, hfit, hcollar⟩ := exists_uniform_fitted_seed_collar Vp Vq h0p h0q
  refine ⟨ρ, hρ, hfit, ?_⟩
  intro Kp Kq hKpspace hKqspace hKpfinite hKqfinite hsubp hsubq
  obtain ⟨C, hCspace, hCfinite, hinner, houter, hKpC, hKqC⟩ :=
    hcollar Kp Kq hKpspace hKqspace hKpfinite hKqfinite hsubp hsubq
  refine ⟨C, hCspace, hCfinite, hinner, houter, hKpC, hKqC, ?_⟩
  intro D hDspace hDfinite hBD
  exact exists_filling_for_shared_boundary_collar Vp Vq h0p h0q ρ hρ hfit Kp Kq C
    hKpspace hCspace hCfinite hinner houter D hDspace hDfinite hBD

end
end RitzMain.Geometry.Collar
