import RitzPk.ResolvedDomainCarrier
import RitzPk.Completion.Core.FacetPathsTopology
import RitzPk.Geometry.PhysicalCoreFields

/-! The boundary of a regular open set filled by a finite fitted complex
is covered by its actual boundary facets. A line segment from the interior
to a generic exterior point avoids all lower-dimensional boundary faces. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.ResolvedDomain
open Set Metric RitzMain.Analysis.Sobolev AffineExpressions Completion
open Completion.HighDim.SourceRelative
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}
    {tests : Finset (Form (E d) × Form (E d))}

/-- A face contained in the boundary cannot itself be a full cell. -/
theorem boundary_face_card_le (M : BoundaryFittedMesh D) {s : Finset (E d)}
    (hs : s ∈ M.complex.faces)
    (hfront : convexHull ℝ (s : Set (E d)) ⊆ frontier (D : Set (E d))) :
    s.card ≤ d := by
  obtain ⟨t,hst⟩ := face_in_topCell M hs
  by_contra! hlt
  have heq : s = t.val :=
    Finset.eq_of_subset_of_card_le hst (by rw [t.property.2]; omega)
  obtain ⟨z,hz⟩ := topCellInterior_nonempty M.complex t
  rw [heq] at hfront
  exact (hfront (interior_subset hz)).2 (D.isOpen.interior_eq.symm ▸ M.interior_fit t hz)

/-- Near any point, every face of a finite complex that is encountered
contains that point. This includes all faces of all dimensions. -/
theorem incident_ball (M : BoundaryFittedMesh D) (x : E d) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ M.complex.faces, ∀ z ∈ ball x r,
      z ∈ convexHull ℝ (s : Set (E d)) → x ∈ convexHull ℝ (s : Set (E d)) := by
  let A := {s ∈ M.complex.faces | x ∉ convexHull ℝ (s : Set (E d))}
  let B := ⋃ s ∈ A, convexHull ℝ (s : Set (E d))
  have hf : A.Finite := M.finite_faces.subset (fun _ h => h.1)
  have hclosed : IsClosed B := hf.isClosed_biUnion
    (fun s _ => (s.finite_toSet.isCompact_convexHull ℝ).isClosed)
  have hxc : x ∈ Bᶜ := by
    intro hx
    obtain ⟨s,hs,hxs⟩ := mem_iUnion₂.mp hx
    exact hs.2 hxs
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hclosed.isOpen_compl.mem_nhds hxc)
  refine ⟨r,hr,?_⟩
  intro s hs z hz hzs
  by_contra hn
  exact hball hz (mem_iUnion₂.mpr ⟨s,⟨hs,hn⟩,hzs⟩)

/-- At a boundary point of a regular open set, both the domain and the
open exterior are met by every ball. -/
theorem boundary_ball_sides (hreg : (D : Set (E d)) = interior (closure (D : Set (E d))))
    {x : E d} (hx : x ∈ frontier (D : Set (E d))) {r : ℝ} (hr : 0 < r) :
    (ball x r ∩ (D : Set (E d))).Nonempty ∧
      (ball x r ∩ (closure (D : Set (E d)))ᶜ).Nonempty := by
  refine ⟨mem_closure_iff.mp hx.1 _ isOpen_ball (mem_ball_self hr),?_⟩
  by_contra h
  have hsub : ball x r ⊆ closure (D : Set (E d)) := by
    intro z hz
    by_contra hn
    exact h ⟨z,hz,hn⟩
  apply hx.2
  rw [D.isOpen.interior_eq,hreg]
  exact interior_maximal hsub isOpen_ball (mem_ball_self hr)

/-- Every boundary point is covered by a genuine facet. The open exterior
is nonempty locally, so its endpoint can avoid every affine span formed
from the initial interior point and a boundary face of codimension ≥ 2. -/
theorem boundary_facet (M : BoundaryFittedMesh D)
    (hreg : (D : Set (E d)) = interior (closure (D : Set (E d))))
    {x : E d} (hx : x ∈ frontier (D : Set (E d))) :
    ∃ s ∈ M.complex.faces, s.card = d ∧ x ∈ convexHull ℝ (s : Set (E d)) ∧
      convexHull ℝ (s : Set (E d)) ⊆ frontier (D : Set (E d)) := by
  obtain ⟨r,hr,hnear⟩ := incident_ball M x
  obtain ⟨⟨y,hyb,hyi⟩,hout⟩ := boundary_ball_sides hreg hx hr
  let A := {s ∈ M.complex.faces | s.card < d}
  have hfinite : A.Finite := M.finite_faces.subset (fun _ h => h.1)
  letI : Fintype A := hfinite.fintype
  let F : A → Finset (E d) := fun f => insert y f.val
  have hcard : ∀ f, (F f).card ≤ d := by
    intro f
    exact (Finset.card_insert_le y f.val).trans f.property.2
  obtain ⟨z,⟨hzb,hzo⟩,havoid⟩ := exists_mem_open_avoiding_finite_affineSpans F hcard _
    (isOpen_ball.inter isClosed_closure.isOpen_compl) hout
  obtain ⟨w,hw,hfront⟩ := frontier_crossing (D := D) (convex_segment y z).isPreconnected
    ⟨y,left_mem_segment ℝ y z,hyi⟩ ⟨z,right_mem_segment ℝ y z,hzo⟩
  have hwb := (convex_ball x r).segment_subset hyb hzb hw
  obtain ⟨s,hs,hws,hsf⟩ := M.boundary_fit w hfront
  refine ⟨s,hs,le_antisymm (boundary_face_card_le M hs hsf) ?_,hnear s hs w hwb hws,hsf⟩
  by_contra! hsmall
  have hyn : y ∉ convexHull ℝ (s : Set (E d)) := by
    intro hys
    exact (hsf hys).2 (by rw [D.isOpen.interior_eq]; exact hyi)
  have hzn : z ∉ affineSpan ℝ (insert y (s : Set (E d))) := by
    simpa only [F,Finset.coe_insert] using havoid ⟨s,hs,hsmall⟩
  exact Set.disjoint_left.mp (segment_disjoint_faceHull_of_avoiding_affineSpan s hyn hzn) hw hws

/-- On the regular open domain each such boundary facet has exactly one
incident full cell. Two distinct neighbors would fill an ambient ball
centered on that same facet. -/
theorem boundary_facet_unique_cell (hd : 2 ≤ d) (M : BoundaryFittedMesh D)
    (hreg : (D : Set (E d)) = interior (closure (D : Set (E d))))
    {s : Finset (E d)} (hs : s ∈ M.complex.faces) (hcard : s.card = d)
    (hfront : convexHull ℝ (s : Set (E d)) ⊆ frontier (D : Set (E d))) :
    ∃! t : simplicialTopCells M.complex, s ⊆ t.val := by
  obtain ⟨t,hst⟩ := face_in_topCell M hs
  refine ⟨t,hst,?_⟩
  intro u hsu
  by_contra hne
  obtain ⟨x,hx⟩ : (convexHull ℝ (s : Set (E d))).Nonempty :=
    convexHull_nonempty_iff.mpr (M.complex.nonempty_of_mem_faces hs)
  obtain ⟨_,f,_,hf,hfu,hft,z,r,hr,hzf,_,hball⟩ :=
    interiorFacetAdjacentOn_of_common_facet_point (by omega) M ⊤ hne s hs hcard
      hsu hst x hx (by trivial)
  have hfs : f = s := (commonFacet_eq_inter M hne hf hfu hft).trans
    (commonFacet_eq_inter M hne hcard hsu hst).symm
  rw [hfs] at hzf
  have hsub : ball z r ⊆ closure (D : Set (E d)) := by
    rw [← M.carrier_eq]
    exact hball.trans (union_subset (M.complex.convexHull_subset_space u.property.1)
      (M.complex.convexHull_subset_space t.property.1))
  apply (hfront hzf).2
  rw [D.isOpen.interior_eq,hreg]
  exact interior_maximal hsub isOpen_ball (mem_ball_self hr)

/-- The facet cover on the very mesh resolving the original tests. -/
theorem facet (R : ResolvedDomain D tests) (_hd : 2 ≤ d)
    (hreg : (D : Set (E d)) = interior (closure (D : Set (E d))))
    {x : E d} (hx : x ∈ frontier (D : Set (E d))) :
    ∃ s ∈ R.mesh.complex.faces, s.card = d ∧ x ∈ convexHull ℝ (s : Set (E d)) ∧
      convexHull ℝ (s : Set (E d)) ⊆ frontier (D : Set (E d)) :=
  boundary_facet R.mesh hreg hx

/-- A comparison-stable part of the boundary is covered by mesh subfaces
of true boundary facets. It can meet arbitrarily many facets. -/
theorem facet_subface (R : ResolvedDomain D tests) (hd : 2 ≤ d)
    (hreg : (D : Set (E d)) = interior (closure (D : Set (E d))))
    {S : Set (E d)} (hS : ∀ x ∈ S, ∀ y, PreservesComparisons tests x y → y ∈ S)
    (hsub : S ⊆ frontier (D : Set (E d))) {x : E d} (hx : x ∈ S) :
    ∃ s ∈ R.mesh.complex.faces, s.card = d ∧
      convexHull ℝ (s : Set (E d)) ⊆ frontier (D : Set (E d)) ∧
      ∃ t ∈ R.mesh.complex.faces, t ⊆ s ∧ x ∈ convexHull ℝ (t : Set (E d)) ∧
        convexHull ℝ (t : Set (E d)) ⊆ S := by
  obtain ⟨s,hs,hcard,hxs,hfront⟩ := R.facet hd hreg (hsub hx)
  exact ⟨s,hs,hcard,hfront,R.subface s hs hS hx hxs⟩

end RitzPk.ResolvedDomain
