import RitzMain.Geometry.SimilarityBoundaryTransport
import RitzPk.Geometry.PhysicalMeshJoin
import RitzMain.Geometry.CoreBoundaryTrace
import RitzMain.Geometry.PrescribedAnnulusTriangulation
import RitzMain.Geometry.CommonBoundarySeedGluing
import RitzMain.Geometry.FiniteComplexPhysicalShape

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical Pointwise

variable {d : ℕ} {Q : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqHostReferenceCollar : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

/-- Whole boundary hulls of actual mesh faces are subordinate to a
proper supporting face. The centroid lies in an actual trace simplex;
the common-face law forces all original vertices into that simplex. -/
theorem hull_boundary_eq_proper_trace (V : Finset (E d))
    (h0 : (0:E d)∈interior (convexHull ℝ (V:Set (E d))))
    (M : PkComplex d) (hspace : M.space=convexHull ℝ (V:Set (E d))) :
    hullRestrictedComplex M (frontier (convexHull ℝ (V:Set (E d))))=
      coreBoundaryTrace V M := by
  ext s
  constructor
  · rintro ⟨hs,hwhole⟩
    have hcent : s.centroid ℝ id∈convexHull ℝ (s:Set (E d)) :=
      s.centroid_mem_convexHull (M.nonempty_of_mem_faces hs)
    have hboundary : s.centroid ℝ id∈(coreBoundaryTrace V M).space := by
      rw [coreBoundaryTrace_space V h0 M hspace]
      exact hwhole hcent
    obtain ⟨t,ht,hct⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hboundary
    have hst := face_centroid_mem_other_face_implies_subset M hs ht.1 hct
    obtain ⟨G,hG,htG⟩ := ht.2
    exact ⟨hs,G,hG,fun x hx => htG (hst hx)⟩
  · intro hs
    exact ⟨hs.1,coreBoundaryTrace_face_hull_subset_frontier V M hs⟩

theorem mesh_frontier_eq_body_frontier (B : BoundaryFittedMesh Q)
    (P : Set (E d)) (hspace : B.complex.space=P)
    (hQ : (Q:Set (E d))=interior P) : frontier (Q:Set (E d))=frontier P := by
  have hc : closure (Q:Set (E d))=P := B.carrier_eq.symm.trans hspace
  have hclosed : IsClosed P := hc ▸ isClosed_closure
  rw [frontier,frontier,Q.isOpen.interior_eq,hc,hclosed.closure_eq,hQ]

/-- The collar is chosen from the fixed boundary mesh and contraction,
before the later signed core triangulation is introduced. -/
theorem exists_centered_reference_collar (V : Finset (E d))
    (h0 : (0:E d)∈interior (convexHull ℝ (V:Set (E d))))
    (B : BoundaryFittedMesh Q)
    (hspace : B.complex.space=convexHull ℝ (V:Set (E d)))
    {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) :
    ∃ C : PkComplex d,
      C.space=convexHull ℝ (V:Set (E d))\interior (δ • convexHull ℝ (V:Set (E d))) ∧
      C.faces.Finite ∧
      restrictComplex C (frontier (δ • convexHull ℝ (V:Set (E d))))=
        scalarBoundaryComplex (coreBoundaryTrace V B.complex) δ hδ.ne' ∧
      restrictComplex C (frontier (convexHull ℝ (V:Set (E d))))=
        coreBoundaryTrace V B.complex := by
  let K := coreBoundaryTrace V B.complex
  have hKspace := coreBoundaryTrace_space V h0 B.complex hspace
  have hKfinite := coreBoundaryTrace_finite_faces V B.complex B.finite_faces
  have hKsub := coreBoundaryTrace_faces_subordinate V B.complex
  have hinnerSub : ∀ s∈(scalarBoundaryComplex K δ hδ.ne').faces,
      ∃ G∈properSupportingFaces (convexHull ℝ (V:Set (E d))), (s:Set (E d))⊆δ • G := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := (scalarBoundaryComplex_mem_faces K δ hδ.ne' s).mp hs
    obtain ⟨G,hG,htG⟩ := hKsub t ht
    refine ⟨G,hG,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨y,htG hy,rfl⟩
  obtain ⟨C,hCspace,hCfinite,hCi,hCo,_⟩ :=
    exists_prescribed_end_annulus_triangulation V h0 hδ hδ1
      (scalarBoundaryComplex K δ hδ.ne') K
      (by rw [scalarBoundaryComplex_space,hKspace])
      (by simpa only [one_smul] using hKspace)
      (scalarBoundaryComplex_finite_faces K δ hδ.ne' hKfinite) hKfinite
      hinnerSub (by simpa only [one_smul] using! hKsub)
  refine ⟨C,?_,hCfinite,?_,?_⟩
  · simpa only [homotheticAnnulus,one_smul] using hCspace
  · simpa only [frontier_smul_set _ δ hδ.ne'] using hCi
  · simpa only [one_smul] using hCo

/-- A later core with exactly the original whole boundary trace
contains the fixed original supporting-face boundary, without assuming
an induced-frontier restriction identity for that core. -/
theorem centered_boundary_le_later_core (V : Finset (E d))
    (h0 : (0:E d)∈interior (convexHull ℝ (V:Set (E d))))
    (B R : BoundaryFittedMesh Q)
    (hspace : B.complex.space=convexHull ℝ (V:Set (E d)))
    (hQ : (Q:Set (E d))=interior (convexHull ℝ (V:Set (E d))))
    (htrace : traceFaceSets R (frontier (Q:Set (E d)))=
      traceFaceSets B (frontier (Q:Set (E d)))) :
    coreBoundaryTrace V B.complex≤R.complex := by
  have hrestriction := hullRestricted_eq_of_traceFaceSets R B _ htrace
  rw [mesh_frontier_eq_body_frontier B _ hspace hQ,
    hull_boundary_eq_proper_trace V h0 B.complex hspace] at hrestriction
  intro s hs
  have hs' : s∈(hullRestrictedComplex R.complex
      (frontier (convexHull ℝ (V:Set (E d))))).faces := by
    rw [hrestriction]
    exact hs
  exact hs'.1

/-- The actual prescribed outer restriction determines exactly the
original whole-face trace, even if the original mesh has interior
chords with endpoints on the boundary. -/
theorem trace_eq_of_boundary_restriction (B R : BoundaryFittedMesh Q)
    (K : PkComplex d)
    (hK : hullRestrictedComplex B.complex (frontier (Q:Set (E d)))=K)
    (hR : restrictComplex R.complex (frontier (Q:Set (E d)))=K) :
    traceFaceSets R (frontier (Q:Set (E d)))=
      traceFaceSets B (frontier (Q:Set (E d))) := by
  ext S
  constructor
  · rintro ⟨s,hs,rfl,hwhole⟩
    have hsK : s∈K.faces := by
      rw [← hR]
      exact ⟨hs,fun x hx => hwhole (subset_convexHull ℝ _ hx)⟩
    have hsB : s∈B.complex.faces := by
      rw [← hK] at hsK
      exact hsK.1
    exact ⟨s,hsB,rfl,hwhole⟩
  · rintro ⟨s,hs,rfl,hwhole⟩
    have hsK : s∈K.faces := by rw [← hK]; exact ⟨hs,hwhole⟩
    have hsR : s∈R.complex.faces := by rw [← hR] at hsK; exact hsK.1
    exact ⟨s,hsR,rfl,hwhole⟩

section Filling
variable (V : Finset (E d))
  (h0 : (0:E d)∈interior (convexHull ℝ (V:Set (E d))))
  (B : BoundaryFittedMesh Q)
  (hspace : B.complex.space=convexHull ℝ (V:Set (E d)))
  (hQ : (Q:Set (E d))=interior (convexHull ℝ (V:Set (E d))))
  (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
  (C : PkComplex d)
  (hCspace : C.space=convexHull ℝ (V:Set (E d))\interior (δ • convexHull ℝ (V:Set (E d))))
  (hCfinite : C.faces.Finite)
  (hCinner : restrictComplex C (frontier (δ • convexHull ℝ (V:Set (E d))))=
    scalarBoundaryComplex (coreBoundaryTrace V B.complex) δ hδ.ne')
  (hCouter : restrictComplex C (frontier (convexHull ℝ (V:Set (E d))))=
    coreBoundaryTrace V B.complex)
  (R : BoundaryFittedMesh Q)
  (htrace : traceFaceSets R (frontier (Q:Set (E d)))=
    traceFaceSets B (frontier (Q:Set (E d))))

include B hspace in
private theorem referenceCore_space :
    (scalarBoundaryComplex R.complex δ hδ.ne').space=δ • convexHull ℝ (V:Set (E d)) := by
  rw [scalarBoundaryComplex_space,R.carrier_eq,← B.carrier_eq,hspace]

include h0 hspace in
private theorem referenceBoundary_space :
    (scalarBoundaryComplex (coreBoundaryTrace V B.complex) δ hδ.ne').space=
      frontier (δ • convexHull ℝ (V:Set (E d))) := by
  rw [scalarBoundaryComplex_space,coreBoundaryTrace_space V h0 B.complex hspace,
    frontier_smul_set _ δ hδ.ne']

include h0 hspace hQ htrace in
private theorem referenceBoundary_le :
    scalarBoundaryComplex (coreBoundaryTrace V B.complex) δ hδ.ne'≤
      scalarBoundaryComplex R.complex δ hδ.ne' :=
  scalarBoundaryComplex_mono (centered_boundary_le_later_core V h0 B R hspace hQ htrace) δ hδ.ne'

include h0 hδ hδ1 in
private theorem referenceCore_inside :
    δ • convexHull ℝ (V:Set (E d))⊆interior (convexHull ℝ (V:Set (E d))) := by
  rintro _ ⟨x,hx,rfl⟩
  have hh := (convex_convexHull ℝ (V:Set (E d))).combo_interior_self_mem_interior
    h0 hx (sub_pos.mpr hδ1) hδ.le (sub_add_cancel 1 δ)
  simpa only [smul_zero,zero_add] using hh

def centeredCoreFillingComplex : PkComplex d :=
  joinSeedWithCollar (δ • convexHull ℝ (V:Set (E d))) (convexHull ℝ (V:Set (E d)))
    (scalarBoundaryComplex R.complex δ hδ.ne') C
    (scalarBoundaryComplex (coreBoundaryTrace V B.complex) δ hδ.ne')
    (referenceCore_space V B hspace δ hδ R) hCspace
    (referenceBoundary_space V h0 B hspace δ hδ)
    (referenceBoundary_le V h0 B hspace hQ δ hδ R htrace) hCinner

include hδ1 in
theorem centeredCoreFilling_space :
    (centeredCoreFillingComplex V h0 B hspace hQ δ hδ C hCspace hCinner R htrace).space=
      convexHull ℝ (V:Set (E d)) :=
  joinSeedWithCollar_space _ _ _ _ _ _ _ _ _ _
    ((referenceCore_inside V h0 δ hδ hδ1).trans interior_subset)

include hδ1 hCouter in
theorem centeredCoreFilling_outer :
    restrictComplex
      (centeredCoreFillingComplex V h0 B hspace hQ δ hδ C hCspace hCinner R htrace)
      (frontier (convexHull ℝ (V:Set (E d))))=coreBoundaryTrace V B.complex :=
  joinSeedWithCollar_restrict_outer _ _ _ _ _ _ _ _ _ _ _
    (referenceCore_inside V h0 δ hδ hδ1) hCouter

theorem centeredCoreFilling_faces :
    (centeredCoreFillingComplex V h0 B hspace hQ δ hδ C hCspace hCinner R htrace).faces=
      (scalarBoundaryComplex R.complex δ hδ.ne').faces∪C.faces := rfl

theorem centeredCoreFilling_core_le :
    scalarBoundaryComplex R.complex δ hδ.ne'≤
      centeredCoreFillingComplex V h0 B hspace hQ δ hδ C hCspace hCinner R htrace :=
  joinSeedWithCollar_contains_core _ _ _ _ _ _ _ _ _ _

theorem centeredCoreFilling_retained :
    restrictComplex
      (centeredCoreFillingComplex V h0 B hspace hQ δ hδ C hCspace hCinner R htrace)
      (δ • convexHull ℝ (V:Set (E d)))=scalarBoundaryComplex R.complex δ hδ.ne' :=
  joinSeedWithCollar_restrict_core _ _ _ _ _ _ _ _ _ _

/-- Every noncore cell lies in the actual closed collar and misses the
open core. This is the exact geometric dichotomy for H01 extension. -/
theorem centeredCoreFilling_exterior {s : Finset (E d)}
    (hs : s∈(centeredCoreFillingComplex V h0 B hspace hQ δ hδ
      C hCspace hCinner R htrace).faces)
    (hnot : s∉(scalarBoundaryComplex R.complex δ hδ.ne').faces) :
    Disjoint (convexHull ℝ (s:Set (E d)))
      (interior (δ • convexHull ℝ (V:Set (E d)))) := by
  have hsC : s∈C.faces := hs.resolve_left hnot
  apply Set.disjoint_left.mpr
  intro x hx hxin
  have hxc := C.convexHull_subset_space hsC hx
  rw [hCspace] at hxc
  exact hxc.2 hxin

def centeredCoreFillingMesh : BoundaryFittedMesh Q where
  complex := centeredCoreFillingComplex V h0 B hspace hQ δ hδ C hCspace hCinner R htrace
  finite_faces := joinSeedWithCollar_finite_faces _ _ _ _ _ _ _ _ _ _
    (scalarBoundaryComplex_finite_faces R.complex δ hδ.ne' R.finite_faces) hCfinite
  carrier_eq := (centeredCoreFilling_space V h0 B hspace hQ δ hδ hδ1
    C hCspace hCinner R htrace).trans (hspace.symm.trans B.carrier_eq)
  interior_fit := by
    intro s
    rw [hQ]
    apply interior_mono
    exact (_root_.Geometry.SimplicialComplex.convexHull_subset_space s.property.1).trans_eq
      (centeredCoreFilling_space V h0 B hspace hQ δ hδ hδ1 C hCspace hCinner R htrace)
  boundary_fit := by
    intro x hx
    have hfront := mesh_frontier_eq_body_frontier B _ hspace hQ
    have hxK : x∈(coreBoundaryTrace V B.complex).space := by
      rw [coreBoundaryTrace_space V h0 B.complex hspace,← hfront]
      exact hx
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxK
    have hsR : s∈(centeredCoreFillingComplex V h0 B hspace hQ δ hδ C hCspace hCinner R htrace).faces := by
      have ho := centeredCoreFilling_outer V h0 B hspace hQ δ hδ hδ1
        C hCspace hCinner hCouter R htrace
      rw [← ho] at hs
      exact hs.1
    refine ⟨s,hsR,hxs,?_⟩
    rw [hfront]
    exact coreBoundaryTrace_face_hull_subset_frontier V B.complex hs

theorem centeredCoreFilling_trace :
    traceFaceSets (centeredCoreFillingMesh V h0 B hspace hQ δ hδ hδ1
      C hCspace hCfinite hCinner hCouter R htrace) (frontier (Q:Set (E d)))=
      traceFaceSets B (frontier (Q:Set (E d))) := by
  apply trace_eq_of_boundary_restriction B _ (coreBoundaryTrace V B.complex)
  · rw [mesh_frontier_eq_body_frontier B _ hspace hQ]
    exact hull_boundary_eq_proper_trace V h0 B.complex hspace
  · rw [mesh_frontier_eq_body_frontier B _ hspace hQ]
    exact centeredCoreFilling_outer V h0 B hspace hQ δ hδ hδ1
      C hCspace hCinner hCouter R htrace

end Filling
end RitzPk.Completion.Geometry.Host
