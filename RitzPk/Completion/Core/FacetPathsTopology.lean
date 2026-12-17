import RitzPk.Completion.Core.FacetPathsSkeleton
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Metric MeasureTheory
open scoped Classical

variable {d : ℕ}

/-- The elementary cardinality bound is sufficient; no independence
assumption is needed for the affine span of this generator set. -/
theorem finite_affineSpan_ne_top_of_card_le (f : Finset (E d)) (hf : f.card ≤ d) :
    affineSpan ℝ (f : Set (E d)) ≠ ⊤ := by
  by_cases h : f.Nonempty
  · letI : Nonempty ↥f := ⟨⟨h.choose, h.choose_spec⟩⟩
    intro htop
    have hdim := finrank_vectorSpan_range_add_one_le ℝ (Subtype.val : ↥f → E d)
    have hv : vectorSpan ℝ (Set.range (Subtype.val : ↥f → E d)) = ⊤ := by
      rw [Subtype.range_coe, ← direction_affineSpan, htop, AffineSubspace.direction_top]
    have hrank := congrArg (fun W : Submodule ℝ (E d) => Module.finrank ℝ W) hv
    rw [hrank, finrank_top, Fintype.card_coe] at hdim
    simp only [E, finrank_euclideanSpace_fin] at hdim
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]
    simp

/-- Every nonempty open set contains a point outside a finite family of
proper affine spans with at most d generators each. -/
theorem exists_mem_open_avoiding_finite_affineSpans
    {I : Type*} [Fintype I] (F : I → Finset (E d))
    (hcard : ∀ i, (F i).card ≤ d) (V : Set (E d))
    (hV : IsOpen V) (hne : V.Nonempty) :
    ∃ z ∈ V, ∀ i, z ∉ affineSpan ℝ (F i : Set (E d)) := by
  let B : Set (E d) := ⋃ i, (affineSpan ℝ (F i : Set (E d)) : Set (E d))
  have hnull : volume B = 0 := by
    apply measure_iUnion_null
    intro i
    exact volume.addHaar_affineSubspace _ (finite_affineSpan_ne_top_of_card_le (F i) (hcard i))
  by_contra h
  have hsub : V ⊆ B := by
    intro z hz
    by_contra hzB
    apply h
    refine ⟨z, hz, ?_⟩
    intro i hi
    exact hzB (mem_iUnion.mpr ⟨i, hi⟩)
  exact (ne_of_gt (hV.measure_pos volume hne)) (measure_mono_null hsub hnull)

def finiteFaceHullUnion {I : Type*} (F : I → Finset (E d)) : Set (E d) :=
  ⋃ i, convexHull ℝ (F i : Set (E d))

/-- Nonempty open intersections survive deletion of the finite face
family.  This is also the overlap witness used in the global stitching. -/
theorem open_sdiff_finiteFaceHullUnion_nonempty
    {I : Type*} [Fintype I] (F : I → Finset (E d))
    (hcard : ∀ i, (F i).card ≤ d) (V : Set (E d))
    (hV : IsOpen V) (hne : V.Nonempty) :
    (V \ finiteFaceHullUnion F).Nonempty := by
  obtain ⟨z, hz, havoid⟩ :=
    exists_mem_open_avoiding_finite_affineSpans F hcard V hV hne
  refine ⟨z, hz, ?_⟩
  intro hbad
  obtain ⟨i, hi⟩ := mem_iUnion.mp hbad
  exact havoid i (convexHull_subset_affineSpan _ hi)

/-- If the endpoint lies outside the span of a face and the initial
point, the segment cannot hit the face away from its initial point.
The initial point is separately assumed outside the actual face hull. -/
theorem segment_disjoint_faceHull_of_avoiding_affineSpan
    (f : Finset (E d)) {x z : E d}
    (hx : x ∉ convexHull ℝ (f : Set (E d)))
    (hz : z ∉ affineSpan ℝ (insert x (f : Set (E d)))) :
    Disjoint (segment ℝ x z) (convexHull ℝ (f : Set (E d))) := by
  apply Set.disjoint_left.mpr
  intro w hw hface
  rw [segment_eq_image_lineMap] at hw
  obtain ⟨t, ht, rfl⟩ := hw
  by_cases ht0 : t = 0
  · subst t
    exact hx (by simpa using hface)
  let A : AffineSubspace ℝ (E d) := affineSpan ℝ (insert x (f : Set (E d)))
  have hxA : x ∈ A := mem_affineSpan ℝ (mem_insert x (f : Set (E d)))
  have hwA : AffineMap.lineMap x z t ∈ A :=
    affineSpan_mono ℝ (subset_insert x (f : Set (E d)))
      (convexHull_subset_affineSpan _ hface)
  have hmem : t⁻¹ • (AffineMap.lineMap x z t - x) + x ∈ A := by
    simpa only [vsub_eq_sub, vadd_eq_add] using
      A.smul_vsub_vadd_mem t⁻¹ hwA hxA hxA
  have hdiff : AffineMap.lineMap x z t - x = t • (z-x) := by
    rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, add_sub_cancel_right]
  rw [hdiff, smul_smul, inv_mul_cancel₀ ht0, one_smul, sub_add_cancel] at hmem
  exact hz hmem

/-- A two-segment detour proves preconnectedness of an open convex set
after deleting finitely many hulls with fewer than d vertices. -/
theorem convex_open_sdiff_finiteFaceHullUnion_preconnected
    {I : Type*} [Fintype I] (F : I → Finset (E d))
    (hcard : ∀ i, (F i).card < d) (V : Set (E d))
    (hV : IsOpen V) (hconv : Convex ℝ V) :
    IsPreconnected (V \ finiteFaceHullUnion F) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let B : Bool × I → Finset (E d) :=
    fun j => insert (if j.1 then x else y) (F j.2)
  have hB (j : Bool × I) : (B j).card ≤ d := by
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_of_lt (hcard j.2))
  obtain ⟨z, hzV, hzB⟩ :=
    exists_mem_open_avoiding_finite_affineSpans B hB V hV ⟨x, hx.1⟩
  have hxavoid (i : I) : z ∉ affineSpan ℝ (insert x (F i : Set (E d))) := by
    simpa [B] using hzB (true, i)
  have hyavoid (i : I) : z ∉ affineSpan ℝ (insert y (F i : Set (E d))) := by
    simpa [B] using hzB (false, i)
  have hsegment {a : E d} (ha : a ∈ V \ finiteFaceHullUnion F)
      (havoid : ∀ i, z ∉ affineSpan ℝ (insert a (F i : Set (E d)))) :
      segment ℝ a z ⊆ V \ finiteFaceHullUnion F := by
    intro w hw
    refine ⟨hconv.segment_subset ha.1 hzV hw, ?_⟩
    intro hbad
    obtain ⟨i, hi⟩ := mem_iUnion.mp hbad
    exact Set.disjoint_left.mp
      (segment_disjoint_faceHull_of_avoiding_affineSpan (F i)
        (fun hai => ha.2 (mem_iUnion.mpr ⟨i, hai⟩)) (havoid i)) hw hi
  refine ⟨segment ℝ x z ∪ segment ℝ y z,
    union_subset (hsegment hx hxavoid) (hsegment hy hyavoid),
    Or.inl (left_mem_segment ℝ x z), Or.inr (left_mem_segment ℝ y z), ?_⟩
  exact IsPreconnected.union z (right_mem_segment ℝ x z) (right_mem_segment ℝ y z)
    (convex_segment (𝕜 := ℝ) x z).isPreconnected
    (convex_segment (𝕜 := ℝ) y z).isPreconnected

/-- Cover the actual open U by balls contained in U, and stitch their
punctured versions using surviving nonempty open intersections. -/
theorem open_preconnected_sdiff_finiteFaceHullUnion
    {I : Type*} [Fintype I] (F : I → Finset (E d))
    (hcard : ∀ i, (F i).card < d) (U : Set (E d))
    (hU : IsOpen U) (hconn : IsPreconnected U) :
    IsPreconnected (U \ finiteFaceHullUnion F) := by
  let B : Type := {q : E d × ℝ // 0 < q.2 ∧ ball q.1 q.2 ⊆ U}
  let V : B → Set (E d) := fun b => ball b.val.1 b.val.2
  have hcover : (⋃ b, V b) = U := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨b, hxb⟩ := mem_iUnion.mp hx
      exact b.property.2 hxb
    · intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
      exact mem_iUnion.mpr ⟨⟨(x, r), hr, hball⟩, mem_ball_self hr⟩
  have hbase : IsPreconnected (⋃ b, V b) := by
    rw [hcover]
    exact hconn
  have hstep {a b : B} (hab : (V a ∩ V b).Nonempty) :
      ((V a \ finiteFaceHullUnion F) ∩ (V b \ finiteFaceHullUnion F)).Nonempty := by
    obtain ⟨z, hz, hnot⟩ := open_sdiff_finiteFaceHullUnion_nonempty F
      (fun i => (hcard i).le) (V a ∩ V b) (isOpen_ball.inter isOpen_ball) hab
    exact ⟨z, ⟨hz.1, hnot⟩, hz.2, hnot⟩
  have hchain (a b : B) : Relation.ReflTransGen
      (fun a b => ((V a \ finiteFaceHullUnion F) ∩
        (V b \ finiteFaceHullUnion F)).Nonempty) a b := by
    have hpath := hbase.transGen_of_iUnion (fun _ => isOpen_ball) a b
      ⟨a.val.1, mem_ball_self a.property.1⟩ ⟨b.val.1, mem_ball_self b.property.1⟩
    exact facetPath_map id (fun h => hstep h) hpath.to_reflTransGen
  have hpunctured : (⋃ b, V b \ finiteFaceHullUnion F) = U \ finiteFaceHullUnion F := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨b, hxb, hnot⟩ := mem_iUnion.mp hx
      exact ⟨b.property.2 hxb, hnot⟩
    · intro x hx
      have hxV : x ∈ ⋃ b, V b := by rw [hcover]; exact hx.1
      obtain ⟨b, hxb⟩ := mem_iUnion.mp hxV
      exact mem_iUnion.mpr ⟨b, hxb, hx.2⟩
  rw [← hpunctured]
  exact IsPreconnected.iUnion_of_reflTransGen
    (fun b => convex_open_sdiff_finiteFaceHullUnion_preconnected F hcard
      (V b) isOpen_ball (convex_ball b.val.1 b.val.2)) hchain

/-- The actual finite physical skeleton satisfies the generic deletion
theorem, with its original strict face-cardinality threshold. -/
theorem actualOpen_sdiff_facetPathSingularSet_preconnected
    {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D)
    (U : TopologicalSpace.Opens (E d)) (hconn : IsConnected (U : Set (E d))) :
    IsPreconnected ((U : Set (E d)) \ facetPathSingularSet M) := by
  let J := {f : Finset (E d) // f ∈ M.complex.faces ∧ f.card < d}
  have hfinite : {f ∈ M.complex.faces | f.card < d}.Finite :=
    M.finite_faces.subset (fun _ hf => hf.1)
  letI : Fintype J := hfinite.fintype
  let F : J → Finset (E d) := Subtype.val
  have heq : finiteFaceHullUnion F = facetPathSingularSet M := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i.val, i.property, hxi⟩
    · intro x hx
      obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨f, hf⟩, hxf⟩
  rw [← heq]
  exact open_preconnected_sdiff_finiteFaceHullUnion F (fun i => i.property.2)
    (U : Set (E d)) U.isOpen hconn.isPreconnected

end RitzPk.Completion
