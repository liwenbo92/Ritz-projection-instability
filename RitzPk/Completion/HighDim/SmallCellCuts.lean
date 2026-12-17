import RitzPk.Completion.HighDim.SourceRelativeTriangulation
import RitzPk.Completion.HighDim.FinitePolyhedralNeighborhoods

/-!
# Finite affine cuts giving genuinely small whole cells

The cut list is constructed from a finite cover by small coordinate cubes.
Both the closed and the strict supporting-halfspace descriptions are proved
from their actual vertices.  A whole set with constant comparison signs and
one point strictly inside such a cube must lie in that closed cube.  Thus
the cut list controls the diameter of every resulting cell, including
lower-dimensional boundary cells, before any relative triangulation.

This supplies an alternative to a separate barycentric-subdivision theorem
in the material schedule: select the desired size first, add these cuts to
the frame/cap/collar partitions, pull all child cuts back to the root, choose
one common root trace mesh, and extend it relatively.  Relative coning stays
inside each cut cell, so it inherits this same size bound.  No claim is made
that independent ordered refinements commute with the packet similarities.

The metric here is the actual product/sup norm of packet source coordinates;
it is not asserted to be the physical Euclidean norm.  Relative clearances
can be chosen in these source coordinates before affine transport.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim.SourceRelative
open Set Metric RitzPk.AffineExpressions RitzMain.Geometry.Collar
open RitzPk.Completion.PolyhedralNeighborhoods
open scoped Classical

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Retain the strict inequalities as well as the closed representation.
They are essential when a point chooses the correct side of a cut. -/
theorem finite_vertex_hull_strict_halfspaces (W : Finset V)
    (hint : (interior (convexHull ℝ (W : Set V))).Nonempty) :
    ∃ A : Finset (Form V),
      convexHull ℝ (W : Set V)={x | ∀ q ∈ A, q.eval x ≤ 0} ∧
      interior (convexHull ℝ (W : Set V))={x | ∀ q ∈ A, q.eval x < 0} := by
  obtain ⟨z,hz⟩ := hint
  let T : V ≃ᴬ[ℝ] V := ContinuousAffineEquiv.constVAdd ℝ V (-z)
  let U : Finset V := W.image T
  have hU : convexHull ℝ (U : Set V)=T '' convexHull ℝ (W : Set V) := by
    have hcoe : (U : Set V)=T '' (W : Set V) := by ext x; simp [U]
    rw [hcoe]
    exact (T.toAffineEquiv.toAffineMap.image_convexHull _).symm
  have hUint : interior (convexHull ℝ (U : Set V)) =
      T '' interior (convexHull ℝ (W : Set V)) := by
    rw [hU]
    exact (T.toHomeomorph.image_interior _).symm
  have h0 : (0 : V) ∈ interior (convexHull ℝ (U : Set V)) := by
    rw [hUint]
    exact ⟨z,hz,by change -z+z=0; exact neg_add_cancel z⟩
  letI : Fintype (PolytopeSupportIndex U) := Fintype.ofFinite _
  let l : PolytopeSupportIndex U → V →L[ℝ] ℝ := polytopeSupportFunctional U h0
  let q : PolytopeSupportIndex U → Form V := fun i => ⟨l i,-(1+l i z)⟩
  have hshift (x : V) :
      x ∈ convexHull ℝ (W : Set V) ↔ T x ∈ convexHull ℝ (U : Set V) := by
    rw [hU]
    exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨y,hy,he⟩ => T.injective he ▸ hy⟩
  have hshiftOpen (x : V) :
      x ∈ interior (convexHull ℝ (W : Set V)) ↔
        T x ∈ interior (convexHull ℝ (U : Set V)) := by
    rw [hUint]
    exact ⟨fun hx => ⟨x,hx,rfl⟩,fun ⟨y,hy,he⟩ => T.injective he ▸ hy⟩
  refine ⟨Finset.univ.image q,?_,?_⟩
  · ext x
    rw [hshift,mem_convexHull_iff_supportFunctional_le_one U h0]
    constructor
    · intro hx a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      have hi := hx i
      change l i (-z+x) ≤ 1 at hi
      rw [map_add,map_neg] at hi
      change l i x+(-(1+l i z)) ≤ 0
      linarith
    · intro hx i
      have hi := hx (q i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      change l i x+(-(1+l i z)) ≤ 0 at hi
      change l i (-z+x) ≤ 1
      rw [map_add,map_neg]
      linarith
  · ext x
    rw [hshiftOpen,mem_interior_convexHull_iff_supportFunctional_lt_one U h0]
    constructor
    · intro hx a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      have hi := hx i
      change l i (-z+x) < 1 at hi
      rw [map_add,map_neg] at hi
      change l i x+(-(1+l i z)) < 0
      linarith
    · intro hx i
      have hi := hx (q i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
      change l i x+(-(1+l i z)) < 0 at hi
      change l i (-z+x) < 1
      rw [map_add,map_neg]
      linarith

def zeroForm : Form V := ⟨0,0⟩

@[simp] theorem zeroForm_eval (x : V) : (zeroForm : Form V).eval x=0 := by
  simp [zeroForm,Form.eval]

/-- A strict interior point excludes the wrong branch of every uniform
comparison.  This is a statement about the whole set, not its vertices. -/
theorem uniform_comparisons_subset_halfspaces (A : Finset (Form V))
    {S : Set V} {x : V} (hx : x ∈ S)
    (hstrict : ∀ q ∈ A, q.eval x < 0)
    (hsign : ∀ q ∈ A, UniformComparison S (q,zeroForm)) :
    S ⊆ {y | ∀ q ∈ A, q.eval y ≤ 0} := by
  intro y hy q hq
  rcases hsign q hq with h | h
  · simpa only [zeroForm_eval] using h y hy
  · have hbad : 0 ≤ q.eval x := by simpa only [zeroForm_eval] using h x hx
    exact False.elim ((not_lt_of_ge hbad) (hstrict q hq))

variable {ι : Type*} [Fintype ι]

/-- A finite *constructed* list of planes makes every nonempty uniformly
signed subset of a given compact carrier have arbitrarily small diameter.
The carrier need not be convex or have ambient interior. -/
theorem exists_small_cell_comparisons
    (K : Set ((ι → ℝ) × ℝ)) (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ tests : Finset (Form ((ι → ℝ) × ℝ) × Form ((ι → ℝ) × ℝ)),
      ∀ S : Set ((ι → ℝ) × ℝ), S.Nonempty → S ⊆ K →
        (∀ q ∈ tests, UniformComparison S q) →
        ∀ x ∈ S, ∀ y ∈ S, dist x y < ε := by
  let r : ℝ := ε/4
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨centers,_hcenters,hcover⟩ := exists_finite_cube_cover hK hr
  have hrepresentation : ∀ z : centers,
      ∃ A : Finset (Form ((ι → ℝ) × ℝ)),
        closedBall (z : (ι → ℝ) × ℝ) r={x | ∀ q ∈ A, q.eval x ≤ 0} ∧
        (∀ x ∈ ball (z : (ι → ℝ) × ℝ) r, ∀ q ∈ A, q.eval x < 0) := by
    intro z
    obtain ⟨W,hW⟩ := closedBall_finite_vertex_hull (z : (ι → ℝ) × ℝ) hr.le
    have hWint : ball (z : (ι → ℝ) × ℝ) r ⊆
        interior (convexHull ℝ (W : Set ((ι → ℝ) × ℝ))) := by
      rw [hW]
      exact interior_maximal ball_subset_closedBall isOpen_ball
    have hint : (interior (convexHull ℝ (W : Set ((ι → ℝ) × ℝ)))).Nonempty := by
      exact ⟨z,hWint (by simpa using hr)⟩
    obtain ⟨A,hA,hAopen⟩ := finite_vertex_hull_strict_halfspaces W hint
    refine ⟨A,hW.symm.trans hA,?_⟩
    intro x hx
    have hi := hWint hx
    rwa [hAopen] at hi
  choose A hclosed hopen using hrepresentation
  let all : Finset (Form ((ι → ℝ) × ℝ)) := Finset.univ.biUnion A
  let tests := all.image (fun q => (q,(zeroForm : Form ((ι → ℝ) × ℝ))))
  refine ⟨tests,?_⟩
  intro S hSne hSK hsign
  obtain ⟨z,hzS⟩ := hSne
  obtain ⟨c,hzc⟩ := mem_iUnion.mp (hcover (hSK hzS))
  have hstrict : ∀ q ∈ A c, q.eval z < 0 := hopen c z hzc
  have hsmall : S ⊆ closedBall (c : (ι → ℝ) × ℝ) r := by
    rw [hclosed c]
    apply uniform_comparisons_subset_halfspaces (A c) hzS hstrict
    intro q hq
    exact hsign (q,zeroForm) (Finset.mem_image.mpr
      ⟨q,Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,hq⟩,rfl⟩)
  intro x hx y hy
  have hxc : dist x (c : (ι → ℝ) × ℝ) ≤ r := hsmall hx
  have hyc : dist y (c : (ι → ℝ) × ℝ) ≤ r := hsmall hy
  calc
    dist x y ≤ dist x (c : (ι → ℝ) × ℝ)+dist (c : (ι → ℝ) × ℝ) y := dist_triangle _ _ _
    _ ≤ r+r := add_le_add hxc (by simpa only [dist_comm] using hyc)
    _ < ε := by dsimp [r]; linarith

/-- Produce the actual finite face-closed small-cell partition before
choosing its prescribed trace triangulation.  Every structural premise of
relative coning except the later boundary data is proved by the constructor.
Original affine formulas and original selected carriers can be retained
using the displayed whole-cell subordination. -/
theorem exists_small_resolved_cell_family
    (C : Set (Set ((ι → ℝ) × ℝ))) (hC : C.Finite)
    (hpoly : ∀ P ∈ C,
      ∃ W : Finset ((ι → ℝ) × ℝ), convexHull ℝ (W : Set ((ι → ℝ) × ℝ))=P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (extra : Finset (Form ((ι → ℝ) × ℝ) × Form ((ι → ℝ) × ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ tests : Finset (Form ((ι → ℝ) × ℝ) × Form ((ι → ℝ) × ℝ)),
      extra ⊆ tests ∧
      let D := polytopalFaceClosure (cutFamily C
        (fun q : tests => comparisonLin q.val) (fun q : tests => comparisonLevel q.val))
      D.Finite ∧ ⋃₀ D=⋃₀ C ∧
      (∀ P ∈ D, P.Nonempty) ∧
      (∀ P ∈ D, ∃ W : Finset ((ι → ℝ) × ℝ),
        convexHull ℝ (W : Set ((ι → ℝ) × ℝ))=P) ∧
      (∀ P ∈ D, ∀ Q ∈ D,
        IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q)) ∧
      (∀ P ∈ D, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ D) ∧
      (∀ P ∈ D, ∃ Q ∈ C, P ⊆ Q) ∧
      (∀ P ∈ D, ∀ q ∈ tests, UniformComparison P q) ∧
      (∀ P ∈ D, ∀ x ∈ P, ∀ y ∈ P, dist x y < ε) := by
  have hcompact : IsCompact (⋃₀ C) := hC.isCompact_sUnion (by
    intro P hPC
    obtain ⟨W,rfl⟩ := hpoly P hPC
    exact W.finite_toSet.isCompact_convexHull ℝ)
  obtain ⟨small,hsmall⟩ := exists_small_cell_comparisons (⋃₀ C) hcompact hε
  let tests := small ∪ extra
  let A := cutFamily C (fun q : tests => comparisonLin q.val)
    (fun q : tests => comparisonLevel q.val)
  have hApoly : ∀ P ∈ A, ∃ W : Finset ((ι → ℝ) × ℝ),
      convexHull ℝ (W : Set ((ι → ℝ) × ℝ))=P :=
    fun _ hP => cutFamily_finite_vertex_hull hpoly hP
  have hAinter : ∀ P ∈ A, ∀ Q ∈ A,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q) :=
    fun _ hP _ hQ => cutFamily_inter_isExposed hinter hP hQ
  have hsub : ∀ P ∈ polytopalFaceClosure A, ∃ Q ∈ C, P ⊆ Q := by
    intro P hP
    obtain ⟨F,hFA,hPF⟩ := polytopalFaceClosure_subset_original hP
    obtain ⟨Q,hQC,hFQ⟩ := cutFamily_original hFA
    exact ⟨Q,hQC,hPF.trans hFQ⟩
  have hsign : ∀ P ∈ polytopalFaceClosure A, ∀ q ∈ tests,
      UniformComparison P q := by
    intro P hP q hq
    obtain ⟨F,hFA,hPF⟩ := polytopalFaceClosure_subset_original hP
    exact comparison_mono hPF (cutFamily_comparison C tests hFA hq)
  refine ⟨tests,Finset.subset_union_right,?_,?_,?_,?_,?_,?_,hsub,hsign,?_⟩
  · exact finite_polytopalFaceClosure (cutFamily_finite C hC _ _) hApoly
  · exact (sUnion_polytopalFaceClosure A).trans (sUnion_cutFamily C _ _)
  · exact fun _ hP => hP.1
  · exact fun _ hP => polytopalFaceClosure_finite_vertex_hull hApoly hP
  · exact fun _ hP _ hQ => polytopalFaceClosure_inter_isExposed hApoly hAinter hP hQ
  · exact fun _ hP _ hPF hFne =>
      polytopalFaceClosure_closed_under_subfaces hApoly hP hPF hFne
  · intro P hP
    apply hsmall P hP.1
    · obtain ⟨Q,hQC,hPQ⟩ := hsub P hP
      exact hPQ.trans (subset_sUnion_of_mem hQC)
    · intro q hq
      exact hsign P hP q (Finset.mem_union_left _ hq)

/-- The comparison constructor and the source triangulation constructor
combine without any small-cell oracle.  All source cells may have lower
dimension, and the output retains exact coverage of every one of them. -/
theorem source_triangulation_arbitrarily_small
    (C : Set (Set ((ι → ℝ) × ℝ))) (hC : C.Finite)
    (hne : ∀ P ∈ C, P.Nonempty)
    (hpoly : ∀ P ∈ C,
      ∃ W : Finset ((ι → ℝ) × ℝ), convexHull ℝ (W : Set ((ι → ℝ) × ℝ))=P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (extra : Finset (Form ((ι → ℝ) × ℝ) × Form ((ι → ℝ) × ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : _root_.Geometry.SimplicialComplex ℝ ((ι → ℝ) × ℝ),
      B.space=⋃₀ C ∧ B.faces.Finite ∧
      (∀ s ∈ B.faces, ∃ P ∈ C, convexHull ℝ (s : Set ((ι → ℝ) × ℝ)) ⊆ P) ∧
      (∀ P ∈ C, (restrictComplex B P).space=P) ∧
      (∀ s ∈ B.faces, ∀ q ∈ extra,
        UniformComparison (convexHull ℝ (s : Set ((ι → ℝ) × ℝ))) q) ∧
      (∀ s ∈ B.faces, ∀ x ∈ convexHull ℝ (s : Set ((ι → ℝ) × ℝ)),
        ∀ y ∈ convexHull ℝ (s : Set ((ι → ℝ) × ℝ)), dist x y < ε) := by
  have hcompact : IsCompact (⋃₀ C) := hC.isCompact_sUnion (by
    intro P hPC
    obtain ⟨W,rfl⟩ := hpoly P hPC
    exact W.finite_toSet.isCompact_convexHull ℝ)
  obtain ⟨tests,htests⟩ := exists_small_cell_comparisons (⋃₀ C) hcompact hε
  obtain ⟨B,hspace,hfinite,hsub,hcell,hsign⟩ :=
    source_comparison_triangulation C hC hne hpoly hinter (tests ∪ extra)
  refine ⟨B,hspace,hfinite,hsub,hcell,?_,?_⟩
  · intro s hs q hq
    exact hsign s hs q (Finset.mem_union_right _ hq)
  · intro s hs
    apply htests (convexHull ℝ (s : Set ((ι → ℝ) × ℝ)))
      (convexHull_nonempty_iff.mpr (B.nonempty_of_mem_faces hs))
    · rw [← hspace]
      exact B.convexHull_subset_space hs
    · intro q hq
      exact hsign s hs q (Finset.mem_union_left _ hq)

end RitzPk.Completion.HighDim.SourceRelative
