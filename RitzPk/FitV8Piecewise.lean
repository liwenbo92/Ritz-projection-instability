import RitzPk.FitV8Affine
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Step
open RitzMain.Geometry RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Completion.Geometry Completion.Geometry.Chamber
open Completion.Geometry.Transition (Mesh Cell)
open Set Metric
open scoped NNReal Classical
variable {d a b : ℕ} {K : Mesh d} {s t : Finset (Point d)}

def full (K : Mesh d) := {s ∈ K.faces | s.card = d+1}

theorem affine_hull {f g : Point d →ᵃ[ℝ] Point d} {U : Cell d}
    (h : EqOn f g U) : EqOn f g (convexHull ℝ U) :=
  (AffineMap.eqOn_affineSpan h).mono (convexHull_subset_affineSpan _)

theorem interpolate (H : Filling a b K) (f : Point d → Point d)
    (zero : ∀ s ∈ full K, ∀ x ∈ hull s, x ∉ interior (P d) → ∀ y ∈ s, f y = 0)
    {M : ℝ} (hm : 0 < M)
    (hs : ∀ s ∈ full K, 0 < physicalInradius (hull s) ∧
      diam (hull s) / physicalInradius (hull s) ≤ M)
    (hv : ∀ u v, 8*M*dist (f u) (f v) ≤ dist u v) :
    ∃ g : Point d → Point d, LipschitzWith (1/2) g ∧
      (∀ x, x ∉ interior (P d) → g x = 0) ∧
      ∀ s ∈ K.faces, ∃ A : Point d →ᵃ[ℝ] Point d, EqOn A f (s : Cell d) ∧
        LipschitzWith (1/2) A ∧ EqOn g A (hull s) := by
  let T := ↥(full K)
  haveI : Finite T := (H.finite.sep _).to_subtype
  choose A hA using fun t : T => nodal t.property.1 t.property.2 f
  have lip (i : T) : LipschitzWith (1/2) (A i) := by
    apply local_lip (s := i.val) _ (hs i i.property).1 hm (hs i i.property).2
    intro x hx y hy
    rw [hA i hx,hA i hy]
    exact hv _ _
  have cover (x : Point d) (hx : x ∈ interior (P d)) : ∃ t : T, x ∈ hull t.val := by
    have hh : x ∈ base d := interior_subset hx
    rw [H.full_cover] at hh
    obtain ⟨s,hs,hx⟩ := mem_iUnion₂.mp hh
    exact ⟨⟨s,hs⟩,hx⟩
  have glued (x : Point d) : ∃ y : Point d, (x ∉ interior (P d) → y = 0) ∧
      ∀ t : T, x ∈ hull t.val → y = A t x := by
    by_cases h : x ∈ interior (P d)
    · obtain ⟨s,hx⟩ := cover x h
      refine ⟨A s x,fun hn => (hn h).elim,?_⟩
      intro t ht
      have hi : x ∈ convexHull ℝ ((s.val : Cell d) ∩ (t.val : Cell d)) := by
        rw [← K.convexHull_inter_convexHull s.property.1 t.property.1]
        exact ⟨hx,ht⟩
      exact affine_hull (f := A s) (g := A t) (fun y hy =>
        (hA s hy.1).trans (hA t hy.2).symm) hi
    · refine ⟨0,fun _ => rfl,fun t ht => ?_⟩
      exact (affine_hull (f := A t) (g := 0) (U := t.val)
        (fun y hy => (hA t hy).trans (zero _ t.property x ht h _ hy)) ht).symm
  choose g hg he using glued
  refine ⟨g,?_,hg,?_⟩
  · let cells : Option T → Cell d := fun i =>
      match i with
      | none => (interior (P d))ᶜ
      | some t => hull t.val
    apply lipschitzOnWith_univ.mp
    apply Prism.lipschitzOnWith_of_convex_closed_cover cells g (convex_univ)
    · rintro (_|t)
      · exact isOpen_interior.isClosed_compl
      · exact (t.val.finite_toSet.isCompact_convexHull ℝ).isClosed
    · intro x _
      by_cases hx : x ∈ interior (P d)
      · obtain ⟨t,ht⟩ := cover x hx
        exact mem_iUnion.mpr ⟨some t,ht⟩
      · exact mem_iUnion.mpr ⟨none,hx⟩
    · rintro (_|t)
      · apply LipschitzOnWith.of_dist_le_mul
        intro x hx y hy
        rw [hg x hx,hg y hy,dist_self]
        positivity
      · apply LipschitzOnWith.of_dist_le_mul
        intro x hx y hy
        rw [he x t hx,he y t hy]
        exact (lip t).dist_le_mul _ _
  · intro s hs
    obtain ⟨t,ht,hst,hc⟩ := H.pure hs
    let i : T := ⟨t,ht,hc⟩
    exact ⟨A i,(hA i).mono hst,lip i,fun x hx => he x i (convexHull_mono hst hx)⟩

end RitzPk.FitV8.Step
