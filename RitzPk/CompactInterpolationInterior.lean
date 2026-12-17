import RitzPk.CompactInterpolation

/-!
# Interior data for locally affine interpolation

The P18 boundary-incidence implication uses only the actual mesh
diameters. It needs no parametric regularity of the boundary cells.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.CompactInterpolation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Set Metric Filter Completion Completion.Public
open scoped Classical Topology Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ : ℝ}

/-- Physical shape on the cells with actual affine charts only. -/
def AffineShape (M : MappedMesh Ω) (κ : ℝ) : Prop :=
  ∀ i, M.WholeMapAffine i →
    0 < physicalInradius (M.T i).cell ∧ diam (M.T i).cell / physicalInradius (M.T i).cell ≤ κ

/-- Use the original numerical vertices of the specified chart. -/
def BoundaryVertex (M : MappedMesh Ω) : Prop :=
  ∀ i, ¬ M.WholeMapAffine i →
    ∃ a : Fin (d+1), (M.T i).forward (M.vertices i a) ∈ frontier (Ω : Set (E d))

theorem affineInterior_of_boundaryVertex (M : ℕ → MappedMesh Ω)
    (hH : Tendsto (fun j => (M j).maxDiameter) atTop (𝓝 0))
    (hv : ∀ᶠ j in atTop, BoundaryVertex (M j)) :
    EventuallyAffineInterior M := by
  intro K hK hKΩ
  obtain ⟨δ,hδ,hthick⟩ := hK.exists_cthickening_subset_open Ω.isOpen hKΩ
  filter_upwards [hv,hH.eventually (ge_mem_nhds hδ)] with j hj hdiam
  intro i hi
  obtain ⟨x,hx,hxK⟩ := nonempty_iff_ne_empty.mpr hi
  by_contra hna
  obtain ⟨a,ha⟩ := hj i hna
  have hz : ((M j).T i).forward ((M j).vertices i a) ∈ ((M j).T i).cell := by
    apply ((M j).T i).mapsForward
    rw [(M j).refSimplex i]
    exact subset_convexHull ℝ _ (mem_range_self a)
  rw [Ω.isOpen.frontier_eq] at ha
  apply ha.2
  apply hthick
  apply mem_cthickening_of_dist_le _ x δ K hxK
  exact (dist_le_diam_of_mem ((M j).T i).compactCell.isBounded hz hx).trans
    ((IntrinsicHost.cell_diameter_le_maximum (M j) i).trans hdiam)

theorem eventually_localAffine (M : ℕ → MappedMesh Ω)
    (ha : EventuallyAffineInterior M) (hf : ∀ᶠ j in atTop, (M j).FaceToFace)
    (hshape : ∀ᶠ j in atTop, AffineShape (M j) κ)
    (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∀ᶠ j in atTop, LocalAffine (M j) K κ := by
  filter_upwards [ha K hK hKΩ,hf,hshape] with j haj hfj hsj
  exact LocalAffine.of_faceToFace (fun i hi => haj i hi.ne_empty)
    (fun i hi => hsj i (haj i hi.ne_empty)) hfj

theorem neighborhood_of_affineInterior (u : TestFunction Ω ℝ ⊤) (M : ℕ → MappedMesh Ω)
    (ha : EventuallyAffineInterior M) (hf : ∀ᶠ j in atTop, (M j).FaceToFace)
    (hshape : ∀ᶠ j in atTop, AffineShape (M j) κ) :
    ∃ K : Set (E d), IsCompact K ∧ K ⊆ (Ω : Set (E d)) ∧
      tsupport (u : E d → ℝ) ⊆ interior K ∧ ∀ᶠ j in atTop, LocalAffine (M j) K κ := by
  obtain ⟨δ,hδ,hK,hKΩ⟩ := compact_test_support_enlargement Ω u
  refine ⟨_,hK,hKΩ,?_,eventually_localAffine M ha hf hshape _ hK hKΩ⟩
  exact (self_subset_thickening hδ _).trans (thickening_subset_interior_cthickening _ _)

theorem neighborhood_of_boundaryVertex (u : TestFunction Ω ℝ ⊤) (M : ℕ → MappedMesh Ω)
    (hH : Tendsto (fun j => (M j).maxDiameter) atTop (𝓝 0))
    (hv : ∀ᶠ j in atTop, BoundaryVertex (M j)) (hf : ∀ᶠ j in atTop, (M j).FaceToFace)
    (hshape : ∀ᶠ j in atTop, AffineShape (M j) κ) :
    ∃ K : Set (E d), IsCompact K ∧ K ⊆ (Ω : Set (E d)) ∧
      tsupport (u : E d → ℝ) ⊆ interior K ∧ ∀ᶠ j in atTop, LocalAffine (M j) K κ :=
  neighborhood_of_affineInterior u M (affineInterior_of_boundaryVertex M hH hv) hf hshape

theorem neighborhood_of_family (u : TestFunction Ω ℝ ⊤) (B : AffineInteriorFamily Ω κ) :
    ∃ K : Set (E d), IsCompact K ∧ K ⊆ (Ω : Set (E d)) ∧
      tsupport (u : E d → ℝ) ⊆ interior K ∧ ∀ᶠ j in atTop, LocalAffine (B.mesh j) K κ :=
  neighborhood_of_affineInterior u B.mesh B.eventuallyAffine (Eventually.of_forall B.faceToFace)
    (Eventually.of_forall (fun j i _ => B.shape j i))

end RitzPk.CompactInterpolation
