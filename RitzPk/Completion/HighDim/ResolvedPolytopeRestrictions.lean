import RitzPk.Completion.HighDim.FinitePolytopeTriangulation
import RitzPk.Completion.HighDim.UniformCutSubordination
import RitzPk.Completion.HighDim.SmallCellCuts

/-!
# Whole-polytope subcomplexes from finite uniform comparisons

A mesh resolving the produced supporting halfspaces of a polytope has
an exact subcomplex on that polytope.  At a saturated plane the containing
simplex may lie on the wrong side; its actual zero-level vertex face is
used instead.  Finite induction retains all previous inequalities.  This
handles boundary and equality strata and does not infer hull containment
from vertices in a nonconvex union.

The finite tests are constructed from finite vertices and nonempty
interiors by the preserved normalized-supporting-face proof.  They can
therefore be included before a common relative source mesh is chosen.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim.SourceRelative
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open RitzPk.Completion.PolyhedralNeighborhoods
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Saturation is resolved by an actual original vertex face. -/
theorem simplex_halfspace_face (K : _root_.Geometry.SimplicialComplex ℝ E)
    {s : Finset E} (hs : s ∈ K.faces) (q : Form E)
    (hsign : UniformComparison (convexHull ℝ (s : Set E)) (q,zeroForm))
    {x : E} (hx : x ∈ convexHull ℝ (s : Set E)) (hxq : q.eval x ≤ 0) :
    ∃ t ∈ K.faces, t ⊆ s ∧ x ∈ convexHull ℝ (t : Set E) ∧
      ∀ y ∈ convexHull ℝ (t : Set E), q.eval y ≤ 0 := by
  rcases hsign with hle | hge
  · exact ⟨s,hs,Finset.Subset.refl _,hx,fun y hy => by simpa using hle y hy⟩
  · have hnonneg : ∀ y ∈ convexHull ℝ (s : Set E), 0 ≤ q.eval y :=
      fun y hy => by simpa using hge y hy
    let t := s.filter (fun y => (-q.lin) y=q.c)
    have htcoe : (t : Set E)=(s : Set E) ∩ {y | (-q.lin) y=q.c} := by
      ext y
      simp [t]
    have hbound : ∀ y ∈ (s : Set E), (-q.lin) y ≤ q.c := by
      intro y hy
      have h := hnonneg y (subset_convexHull ℝ _ hy)
      change 0 ≤ q.lin y+q.c at h
      change -q.lin y ≤ q.c
      linarith
    have hcut : convexHull ℝ (t : Set E)=
        convexHull ℝ (s : Set E) ∩ {y | (-q.lin) y=q.c} := by
      rw [htcoe,← convexHull_inter_supporting_level (s : Set E) (-q.lin) q.c hbound]
    have hxt : x ∈ convexHull ℝ (t : Set E) := by
      rw [hcut]
      refine ⟨hx,?_⟩
      have h := hnonneg x hx
      change 0 ≤ q.lin x+q.c at h
      change q.lin x+q.c ≤ 0 at hxq
      change -q.lin x=q.c
      linarith
    have hne : t.Nonempty := convexHull_nonempty_iff.mp ⟨x,hxt⟩
    refine ⟨t,K.down_closed hs (Finset.filter_subset _ _) hne,
      Finset.filter_subset _ _,hxt,?_⟩
    intro y hy
    have hyq := ((show y ∈ convexHull ℝ (s : Set E) ∩
      {y | (-q.lin) y=q.c} by rwa [← hcut])).2
    change -q.lin y=q.c at hyq
    change q.lin y+q.c ≤ 0
    linarith

/-- All finite weak inequalities are retained simultaneously, including
points where several supporting planes meet. -/
theorem simplex_finite_halfspace_face (K : _root_.Geometry.SimplicialComplex ℝ E)
    (A : Finset (Form E))
    (hsign : ∀ s ∈ K.faces, ∀ q ∈ A,
      UniformComparison (convexHull ℝ (s : Set E)) (q,zeroForm))
    {x : E} (hxK : x ∈ K.space) (hxA : x ∈ halfspaceIntersection A) :
    ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set E) ∧
      convexHull ℝ (s : Set E) ⊆ halfspaceIntersection A := by
  induction A using Finset.induction_on with
  | empty =>
      obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxK
      exact ⟨s,hs,hxs,fun y _ q hq => by simp at hq⟩
  | @insert q A hq ih =>
      obtain ⟨s,hs,hxs,hsA⟩ := ih
        (fun s hs r hr => hsign s hs r (Finset.mem_insert_of_mem hr))
        (fun r hr => hxA r (Finset.mem_insert_of_mem hr))
      obtain ⟨t,ht,hts,hxt,htq⟩ := simplex_halfspace_face K hs q
        (hsign s hs q (Finset.mem_insert_self _ _)) hxs
        (hxA q (Finset.mem_insert_self _ _))
      refine ⟨t,ht,hxt,?_⟩
      intro y hy r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact htq y hy
      · exact hsA ((convexHull_mono (show (t : Set E) ⊆ (s : Set E) from hts)) hy) r hr

theorem hullRestriction_halfspace_space (K : _root_.Geometry.SimplicialComplex ℝ E)
    (A : Finset (Form E))
    (hsign : ∀ s ∈ K.faces, ∀ q ∈ A,
      UniformComparison (convexHull ℝ (s : Set E)) (q,zeroForm)) :
    (hullRestriction K (halfspaceIntersection A)).space=K.space ∩ halfspaceIntersection A := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact ⟨_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,hs.1,hxs⟩,hs.2 hxs⟩
  · rintro x ⟨hxK,hxA⟩
    obtain ⟨s,hs,hxs,hsA⟩ := simplex_finite_halfspace_face K A hsign hxK hxA
    exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,⟨hs,hsA⟩,hxs⟩

/-- The finite supporting cuts are produced, rather than postulated as
a polyhedral compatibility certificate.  Any later mesh resolving them
has exact whole-hull subcomplexes for all original polytopes. -/
theorem finite_polytope_restriction_tests {ι : Type*} [Fintype ι]
    (P : ι → Set E)
    (hpoly : ∀ i, ∃ V : Finset E, convexHull ℝ (V : Set E)=P i)
    (hint : ∀ i, (interior (P i)).Nonempty) :
    ∃ tests : Finset (Form E × Form E),
      ∀ K : _root_.Geometry.SimplicialComplex ℝ E,
        (∀ s ∈ K.faces, ∀ q ∈ tests,UniformComparison (convexHull ℝ (s : Set E)) q) →
        ∀ i, (hullRestriction K (P i)).space=K.space ∩ P i := by
  have hex (i : ι) : ∃ A : Finset (Form E), P i=halfspaceIntersection A := by
    obtain ⟨V,hV⟩ := hpoly i
    rw [← hV]
    exact finite_vertex_hull_halfspaces V (by rw [hV]; exact hint i)
  choose A hA using hex
  let tests : Finset (Form E × Form E) :=
    (Finset.univ.biUnion A).image (fun q => (q,zeroForm))
  refine ⟨tests,?_⟩
  intro K hK i
  rw [hA i]
  apply hullRestriction_halfspace_space
  intro s hs q hq
  exact hK s hs (q,zeroForm) (Finset.mem_image.mpr
    ⟨q,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩,rfl⟩)

end RitzPk.Completion.HighDim.SourceRelative
