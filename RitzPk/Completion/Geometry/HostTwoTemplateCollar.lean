import RitzPk.Completion.Geometry.HostReferenceBounds

/-!
# A real fixed collar with different inner and outer templates

The canonical seed's depth-zero boundary need not be the unsplit boundary
of a supplied host simplex. This file keeps those two actual templates
distinct. The protected prescribed-annulus constructor gives a single
fixed collar with the canonical trace on its contracted inner end and
the requested host trace on its outer end. Every later core with the
same canonical trace is joined to that collar.

The resulting actual finite mesh has the requested whole outer trace,
retains the entire contracted core and keeps both terms in its minimum.
The collar and its shape/minimum constants precede every later core.
This is a fixed homothetic construction. It does not prove the varying
anisotropic low-H10 transition mesh or transport an instability field.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical Pointwise

variable {d : ℕ} {Q : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqHostTwoTemplateCollar : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

/-- Two different genuine boundary meshes of the same fixed body are
prescribed at the two ends. Neither trace is silently replaced. -/
theorem exists_centered_two_template_collar (V : Finset (E d))
    (h0 : (0:E d)∈interior (convexHull ℝ (V:Set (E d))))
    (Binner Bouter : BoundaryFittedMesh Q)
    (hinnerSpace : Binner.complex.space=convexHull ℝ (V:Set (E d)))
    (houterSpace : Bouter.complex.space=convexHull ℝ (V:Set (E d)))
    {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) :
    ∃ C : PkComplex d,
      C.space=convexHull ℝ (V:Set (E d))\interior (δ • convexHull ℝ (V:Set (E d))) ∧
      C.faces.Finite ∧
      restrictComplex C (frontier (δ • convexHull ℝ (V:Set (E d))))=
        scalarBoundaryComplex (coreBoundaryTrace V Binner.complex) δ hδ.ne' ∧
      restrictComplex C (frontier (convexHull ℝ (V:Set (E d))))=
        coreBoundaryTrace V Bouter.complex := by
  let Ki := coreBoundaryTrace V Binner.complex
  let Ko := coreBoundaryTrace V Bouter.complex
  have hiSpace := coreBoundaryTrace_space V h0 Binner.complex hinnerSpace
  have hoSpace := coreBoundaryTrace_space V h0 Bouter.complex houterSpace
  have hiFinite := coreBoundaryTrace_finite_faces V Binner.complex Binner.finite_faces
  have hoFinite := coreBoundaryTrace_finite_faces V Bouter.complex Bouter.finite_faces
  have hiSub := coreBoundaryTrace_faces_subordinate V Binner.complex
  have hoSub := coreBoundaryTrace_faces_subordinate V Bouter.complex
  have hiScaled : ∀ s∈(scalarBoundaryComplex Ki δ hδ.ne').faces,
      ∃ G∈properSupportingFaces (convexHull ℝ (V:Set (E d))), (s:Set (E d))⊆δ • G := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := (scalarBoundaryComplex_mem_faces Ki δ hδ.ne' s).mp hs
    obtain ⟨G,hG,htG⟩ := hiSub t ht
    refine ⟨G,hG,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨y,htG hy,rfl⟩
  obtain ⟨C,hspace,hfinite,hinner,houter,_⟩ :=
    exists_prescribed_end_annulus_triangulation V h0 hδ hδ1
      (scalarBoundaryComplex Ki δ hδ.ne') Ko
      (by rw [scalarBoundaryComplex_space,hiSpace])
      (by simpa only [one_smul] using hoSpace)
      (scalarBoundaryComplex_finite_faces Ki δ hδ.ne' hiFinite) hoFinite
      hiScaled (by simpa only [one_smul] using! hoSub)
  refine ⟨C,?_,hfinite,?_,?_⟩
  · simpa only [homotheticAnnulus,one_smul] using hspace
  · simpa only [frontier_smul_set _ δ hδ.ne'] using hinner
  · simpa only [one_smul] using houter

/-- Both collar constants are selected from the fixed two-template
annulus before any later canonical input or completed core. -/
theorem exists_centered_two_template_collar_bounds (hd : 0<d)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (V : Finset (E d))
    (h0 : (0:E d)∈interior (convexHull ℝ (V:Set (E d))))
    (Binner Bouter : BoundaryFittedMesh Q)
    (hinnerSpace : Binner.complex.space=convexHull ℝ (V:Set (E d)))
    (houterSpace : Bouter.complex.space=convexHull ℝ (V:Set (E d)))
    {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) :
    ∃ C : PkComplex d, ∃ a κ : ℝ,
      0<a ∧ 0<κ ∧
      C.space=convexHull ℝ (V:Set (E d))\interior (δ • convexHull ℝ (V:Set (E d))) ∧
      C.faces.Finite ∧
      restrictComplex C (frontier (δ • convexHull ℝ (V:Set (E d))))=
        scalarBoundaryComplex (coreBoundaryTrace V Binner.complex) δ hδ.ne' ∧
      restrictComplex C (frontier (convexHull ℝ (V:Set (E d))))=
        coreBoundaryTrace V Bouter.complex ∧
      (∀ s∈C.faces, s.card=d+1 → a≤diam (convexHull ℝ (s:Set (E d)))) ∧
      fullFacePhysicalShapeBound d C κ := by
  obtain ⟨C,hspace,hfinite,hinner,houter⟩ :=
    exists_centered_two_template_collar V h0 Binner Bouter hinnerSpace houterSpace hδ hδ1
  obtain ⟨a,κ,ha,hκ,hminimum,hshape⟩ := fixed_collar_minimum_shape hd b C hfinite
  exact ⟨C,a,κ,ha,hκ,hspace,hfinite,hinner,houter,hminimum,hshape⟩

section Filling
variable (V : Finset (E d))
  (h0 : (0:E d)∈interior (convexHull ℝ (V:Set (E d))))
  (Binner Bouter : BoundaryFittedMesh Q)
  (hinnerSpace : Binner.complex.space=convexHull ℝ (V:Set (E d)))
  (houterSpace : Bouter.complex.space=convexHull ℝ (V:Set (E d)))
  (hQ : (Q:Set (E d))=interior (convexHull ℝ (V:Set (E d))))
  (δ : ℝ) (hδ : 0<δ) (hδ1 : δ<1)
  (C : PkComplex d)
  (hCspace : C.space=convexHull ℝ (V:Set (E d))\interior (δ • convexHull ℝ (V:Set (E d))))
  (hCfinite : C.faces.Finite)
  (hCinner : restrictComplex C (frontier (δ • convexHull ℝ (V:Set (E d))))=
    scalarBoundaryComplex (coreBoundaryTrace V Binner.complex) δ hδ.ne')
  (hCouter : restrictComplex C (frontier (convexHull ℝ (V:Set (E d))))=
    coreBoundaryTrace V Bouter.complex)
  (R : BoundaryFittedMesh Q)
  (htrace : traceFaceSets R (frontier (Q:Set (E d)))=
    traceFaceSets Binner (frontier (Q:Set (E d))))

include hδ1 hCouter in
theorem centeredTwoTemplateFilling_outer :
    restrictComplex
      (centeredCoreFillingComplex V h0 Binner hinnerSpace hQ δ hδ C hCspace hCinner R htrace)
      (frontier (convexHull ℝ (V:Set (E d))))=coreBoundaryTrace V Bouter.complex := by
  have hinside : δ • convexHull ℝ (V:Set (E d))⊆interior (convexHull ℝ (V:Set (E d))) := by
    rintro _ ⟨x,hx,rfl⟩
    have hh := (convex_convexHull ℝ (V:Set (E d))).combo_interior_self_mem_interior
      h0 hx (sub_pos.mpr hδ1) hδ.le (sub_add_cancel 1 δ)
    simpa only [smul_zero,zero_add] using hh
  exact joinSeedWithCollar_restrict_outer _ _ _ _ _ _ _ _ _ _ _ hinside hCouter

/-- The whole actual later core is joined to the already fixed collar.
The requested outer mesh supplies only the outer trace, not new core data. -/
def centeredTwoTemplateFillingMesh : BoundaryFittedMesh Q where
  complex := centeredCoreFillingComplex V h0 Binner hinnerSpace hQ δ hδ C hCspace hCinner R htrace
  finite_faces := by
    change ((scalarBoundaryComplex R.complex δ hδ.ne').faces∪C.faces).Finite
    exact (scalarBoundaryComplex_finite_faces R.complex δ hδ.ne' R.finite_faces).union hCfinite
  carrier_eq := (centeredCoreFilling_space V h0 Binner hinnerSpace hQ δ hδ hδ1
    C hCspace hCinner R htrace).trans (hinnerSpace.symm.trans Binner.carrier_eq)
  interior_fit := by
    intro s
    rw [hQ]
    apply interior_mono
    exact (_root_.Geometry.SimplicialComplex.convexHull_subset_space s.property.1).trans_eq
      (centeredCoreFilling_space V h0 Binner hinnerSpace hQ δ hδ hδ1 C hCspace hCinner R htrace)
  boundary_fit := by
    intro x hx
    have hfront := mesh_frontier_eq_body_frontier Bouter _ houterSpace hQ
    have hxK : x∈(coreBoundaryTrace V Bouter.complex).space := by
      rw [coreBoundaryTrace_space V h0 Bouter.complex houterSpace,← hfront]
      exact hx
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxK
    have hsF : s∈(centeredCoreFillingComplex V h0 Binner hinnerSpace hQ δ hδ
        C hCspace hCinner R htrace).faces := by
      have ho := centeredTwoTemplateFilling_outer V h0 Binner Bouter hinnerSpace hQ δ hδ hδ1
        C hCspace hCinner hCouter R htrace
      rw [← ho] at hs
      exact hs.1
    refine ⟨s,hsF,hxs,?_⟩
    rw [hfront]
    exact coreBoundaryTrace_face_hull_subset_frontier V Bouter.complex hs

theorem centeredTwoTemplateFilling_trace :
    traceFaceSets (centeredTwoTemplateFillingMesh V h0 Binner Bouter hinnerSpace houterSpace
      hQ δ hδ hδ1 C hCspace hCfinite hCinner hCouter R htrace) (frontier (Q:Set (E d)))=
      traceFaceSets Bouter (frontier (Q:Set (E d))) := by
  apply trace_eq_of_boundary_restriction Bouter _ (coreBoundaryTrace V Bouter.complex)
  · rw [mesh_frontier_eq_body_frontier Bouter _ houterSpace hQ]
    exact hull_boundary_eq_proper_trace V h0 Bouter.complex houterSpace
  · rw [mesh_frontier_eq_body_frontier Bouter _ houterSpace hQ]
    exact centeredTwoTemplateFilling_outer V h0 Binner Bouter hinnerSpace hQ δ hδ hδ1
      C hCspace hCinner hCouter R htrace

theorem centeredTwoTemplateFilling_faces :
    (centeredTwoTemplateFillingMesh V h0 Binner Bouter hinnerSpace houterSpace
      hQ δ hδ hδ1 C hCspace hCfinite hCinner hCouter R htrace).complex.faces=
      (scalarBoundaryComplex R.complex δ hδ.ne').faces∪C.faces := rfl

theorem centeredTwoTemplateFilling_core_le :
    scalarBoundaryComplex R.complex δ hδ.ne'≤
      (centeredTwoTemplateFillingMesh V h0 Binner Bouter hinnerSpace houterSpace
        hQ δ hδ hδ1 C hCspace hCfinite hCinner hCouter R htrace).complex :=
  centeredCoreFilling_core_le V h0 Binner hinnerSpace hQ δ hδ C hCspace hCinner R htrace

theorem centeredTwoTemplateFilling_retained :
    restrictComplex
      (centeredTwoTemplateFillingMesh V h0 Binner Bouter hinnerSpace houterSpace
        hQ δ hδ hδ1 C hCspace hCfinite hCinner hCouter R htrace).complex
      (δ • convexHull ℝ (V:Set (E d)))=scalarBoundaryComplex R.complex δ hδ.ne' :=
  centeredCoreFilling_retained V h0 Binner hinnerSpace hQ δ hδ C hCspace hCinner R htrace

/-- The actual finite minimum retains the fixed collar term and the
entire contracted-core term; all bounds refer to this same filling. -/
theorem centeredTwoTemplateFilling_minimum_shape
    (hQne : (Q:Set (E d)).Nonempty) {a κR κC : ℝ}
    (hRshape : R.ShapeBound κR)
    (hCmin : ∀ s∈C.faces, s.card=d+1 → a≤diam (convexHull ℝ (s:Set (E d))))
    (hCshape : fullFacePhysicalShapeBound d C κC) :
    let F := centeredTwoTemplateFillingMesh V h0 Binner Bouter hinnerSpace houterSpace
      hQ δ hδ hδ1 C hCspace hCfinite hCinner hCouter R htrace
    min (δ*R.minDiameter) a≤F.minDiameter ∧ F.ShapeBound (max κR κC) :=
  fitted_reference_minimum_shape R _ hQne C hδ hRshape hCmin hCshape rfl

end Filling
end RitzPk.Completion.Geometry.Host
