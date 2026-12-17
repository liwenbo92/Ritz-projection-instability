import RitzPk.Completion.HighDim.RelativeCutFaces

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim.SourceRelative
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The witness is a nonempty exposed face of an actual cut cell. Both
directions of every weak comparison are retained, so equality strata are
not silently assigned to a chamber lying on the wrong side. -/
theorem resolved_face_preserving_weak_comparisons
    (C : Set (Set E)) (tests : Finset (Form E × Form E))
    {P : Set E} (hP : P ∈ C) {x : E} (hx : x ∈ P) :
    ∃ G ∈ resolvedFaces C tests, x ∈ G ∧ G ⊆ P ∧
      ∀ q ∈ tests,
        ((q.1.eval x ≤ q.2.eval x → ∀ y ∈ G, q.1.eval y ≤ q.2.eval y) ∧
         (q.2.eval x ≤ q.1.eval x → ∀ y ∈ G, q.2.eval y ≤ q.1.eval y)) := by
  let l : tests → E →L[ℝ] ℝ := fun q => comparisonLin q.val
  let c : tests → ℝ := fun q => comparisonLevel q.val
  let σ : tests → Bool := fun q => if l q x ≤ c q then true else false
  let τ : tests → Bool := fun q => if l q x < c q then true else false
  let S := hyperplaneSignCell P l c σ
  let T := hyperplaneSignCell P l c τ
  have hxS : x ∈ S := by
    apply (mem_hyperplaneSignCell P l c σ x).mpr
    refine ⟨hx,?_⟩
    intro q
    by_cases hq : l q x ≤ c q
    · simpa only [σ,if_pos hq,ite_true] using hq
    · simpa only [σ,if_neg hq,Bool.false_eq_true,ite_false] using
        le_of_lt (lt_of_not_ge hq)
  have hxT : x ∈ T := by
    apply (mem_hyperplaneSignCell P l c τ x).mpr
    refine ⟨hx,?_⟩
    intro q
    by_cases hq : l q x < c q
    · simpa only [τ,if_pos hq,ite_true] using hq.le
    · simpa only [τ,if_neg hq,Bool.false_eq_true,ite_false] using le_of_not_gt hq
  have hS : S ∈ finiteHyperplaneArrangement P l c := ⟨⟨x,hxS⟩,σ,rfl⟩
  have hT : T ∈ finiteHyperplaneArrangement P l c := ⟨⟨x,hxT⟩,τ,rfl⟩
  have hexposed : IsExposed ℝ S (S ∩ T) :=
    (finiteHyperplaneArrangement_inter_isExposed P l c hS hT).1
  refine ⟨S ∩ T,⟨⟨x,hxS,hxT⟩,S,mem_iUnion₂.mpr ⟨P,hP,hS⟩,hexposed⟩,
    ⟨hxS,hxT⟩,(inter_subset_left.trans (hyperplaneSignCell_subset P l c σ)),?_⟩
  intro q hq
  let i : tests := ⟨q,hq⟩
  constructor
  · intro hqx y hy
    have hi : l i x ≤ c i := (comparison_le q x).mpr hqx
    have hyi := ((mem_hyperplaneSignCell P l c σ y).mp hy.1).2 i
    apply (comparison_le q y).mp
    simpa only [σ,if_pos hi,ite_true] using hyi
  · intro hqx y hy
    have hi : ¬ l i x < c i := not_lt_of_ge ((comparison_ge q x).mpr hqx)
    have hyi := ((mem_hyperplaneSignCell P l c τ y).mp hy.2).2 i
    apply (comparison_ge q y).mp
    simpa only [τ,if_neg hi,Bool.false_eq_true,ite_false] using hyi

end RitzPk.Completion.HighDim.SourceRelative
