import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Bounded

/-! A convex cell avoiding the frontier is on one side. If it meets the
frontier and is small, the exact scalar level description applies to it. -/
set_option autoImplicit false
open Set Metric

namespace RitzMain.Geometry

/-- An open set's frontier separates its interior from the complement of
its closure, also when the ambient open set has several components. -/
theorem preconnected_subset_or_disjoint_closure_of_disjoint_frontier
    {X : Type*} [TopologicalSpace X] {T U : Set X} (hT : IsPreconnected T)
    (hU : IsOpen U) (hF : Disjoint T (frontier U)) :
    T ⊆ U ∨ Disjoint T (closure U) := by
  have hIn : closure U ∩ T ⊆ U := by
    intro x hx
    by_contra hxu
    have hxf : x ∈ frontier U := by
      rw [frontier, hU.interior_eq]
      exact ⟨hx.1, hxu⟩
    exact Set.disjoint_left.mp hF hx.2 hxf
  by_cases h : (T ∩ U).Nonempty
  · exact Or.inl (hT.subset_of_closure_inter_subset hU h hIn)
  · right
    exact Set.disjoint_left.mpr fun _ hxT hxcl => h ⟨_, hxT, hIn ⟨hxcl, hxT⟩⟩

theorem convex_subset_or_disjoint_closure_of_disjoint_frontier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T U : Set E}
    (hT : Convex ℝ T) (hU : IsOpen U) (hF : Disjoint T (frontier U)) :
    T ⊆ U ∨ Disjoint T (closure U) :=
  preconnected_subset_or_disjoint_closure_of_disjoint_frontier hT.isPreconnected hU hF

/-- A bounded cell with one point near the reference set lies in the collar
if its diameter fits within the remaining radius. -/
theorem subset_thickening_of_diam_add_lt_of_mem
    {X : Type*} [MetricSpace X] {T S : Set X} (hT : Bornology.IsBounded T)
    {x z : X} (hx : x ∈ T) (hz : z ∈ S) {b r : ℝ} (hxz : dist x z ≤ b)
    (hsmall : diam T + b < r) : T ⊆ thickening r S := by
  intro y hy
  refine mem_thickening_iff.2 ⟨z, hz, ?_⟩
  calc
    dist y z ≤ dist y x + dist x z := dist_triangle _ _ _
    _ ≤ diam T + b := add_le_add (dist_le_diam_of_mem hT hy hx) hxz
    _ < r := hsmall

/-- A boundary cell admits the literal closed halfspace description whenever
its scalar field is affine there. The equalities below apply to arbitrary
fields with the given exact collar sign relations. -/
theorem convexCell_level_classification
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T U S : Set E}
    (hT : Convex ℝ T) (hbounded : Bornology.IsBounded T) (hU : IsOpen U)
    {f : E → ℝ} {a b r : ℝ}
    (hnear : ∀ x ∈ frontier U, ∃ z ∈ S, dist x z ≤ b)
    (hsmall : diam T + b < r)
    (hsign : ∀ x ∈ thickening r S,
      (x ∈ U ↔ f x < a) ∧ (x ∈ frontier U ↔ f x = a) ∧
        (x ∉ closure U ↔ a < f x)) :
    T ⊆ U ∨ Disjoint T (closure U) ∨
      (T ⊆ thickening r S ∧
        T ∩ U = {x ∈ T | f x < a} ∧
        T ∩ frontier U = {x ∈ T | f x = a} ∧
        T ∩ closure U = {x ∈ T | f x ≤ a}) := by
  by_cases hF : Disjoint T (frontier U)
  · rcases convex_subset_or_disjoint_closure_of_disjoint_frontier hT hU hF with hin | hout
    · exact Or.inl hin
    · exact Or.inr (Or.inl hout)
  · obtain ⟨x, hxT, hxF⟩ := not_disjoint_iff_nonempty_inter.mp hF
    obtain ⟨z, hzS, hxz⟩ := hnear x hxF
    have hCollar := subset_thickening_of_diam_add_lt_of_mem hbounded hxT hzS hxz hsmall
    have hclosed (y : E) (hy : y ∈ T) : y ∈ closure U ↔ f y ≤ a := by
      simpa only [not_not, not_lt] using not_congr (hsign y (hCollar hy)).2.2
    refine Or.inr (Or.inr ⟨hCollar, ?_, ?_, ?_⟩)
    · ext y
      exact ⟨fun h => ⟨h.1, (hsign y (hCollar h.1)).1.mp h.2⟩,
        fun h => ⟨h.1, (hsign y (hCollar h.1)).1.mpr h.2⟩⟩
    · ext y
      exact ⟨fun h => ⟨h.1, (hsign y (hCollar h.1)).2.1.mp h.2⟩,
        fun h => ⟨h.1, (hsign y (hCollar h.1)).2.1.mpr h.2⟩⟩
    · ext y
      exact ⟨fun h => ⟨h.1, (hclosed y h.1).mp h.2⟩,
        fun h => ⟨h.1, (hclosed y h.1).mpr h.2⟩⟩

end RitzMain.Geometry
