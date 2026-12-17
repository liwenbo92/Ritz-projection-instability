import Mathlib.Topology.Connected.Basic

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open Set

/-- A finite closed cover transports preconnectedness into relation
paths when intersections in the actual set produce those paths. -/
theorem facetPath_of_preconnected_finite_closed_cover
    {X I : Type*} [TopologicalSpace X] [Finite I]
    (S : Set X) (cells : I → Set X) (r : I → I → Prop)
    (hS : IsPreconnected S) (hclosed : ∀ i, IsClosed (cells i))
    (hcover : S ⊆ ⋃ i, cells i) (hmeet : ∀ i, (S ∩ cells i).Nonempty)
    (hstep : ∀ i j, (S ∩ (cells i ∩ cells j)).Nonempty →
      Relation.ReflTransGen r i j) :
    ∀ i j, Relation.ReflTransGen r i j := by
  classical
  intro i j
  by_contra hij
  let L : Set X := ⋃ a : {a : I // Relation.ReflTransGen r i a}, cells a.val
  let R : Set X := ⋃ a : {a : I // ¬ Relation.ReflTransGen r i a}, cells a.val
  have hL : IsClosed L := isClosed_iUnion_of_finite (fun a => hclosed a.val)
  have hR : IsClosed R := isClosed_iUnion_of_finite (fun a => hclosed a.val)
  have hLR : S ⊆ L ∪ R := by
    intro x hx
    obtain ⟨a, hxa⟩ := mem_iUnion.mp (hcover hx)
    by_cases ha : Relation.ReflTransGen r i a
    · exact Or.inl (mem_iUnion.mpr ⟨⟨a, ha⟩, hxa⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨a, ha⟩, hxa⟩)
  have hSL : (S ∩ L).Nonempty := by
    obtain ⟨x, hxS, hxi⟩ := hmeet i
    exact ⟨x, hxS, mem_iUnion.mpr ⟨⟨i, Relation.ReflTransGen.refl⟩, hxi⟩⟩
  have hSR : (S ∩ R).Nonempty := by
    obtain ⟨x, hxS, hxj⟩ := hmeet j
    exact ⟨x, hxS, mem_iUnion.mpr ⟨⟨j, hij⟩, hxj⟩⟩
  obtain ⟨x, hxS, hxL, hxR⟩ :=
    isPreconnected_closed_iff.mp hS L R hL hR hLR hSL hSR
  obtain ⟨a, hxa⟩ := mem_iUnion.mp hxL
  obtain ⟨b, hxb⟩ := mem_iUnion.mp hxR
  exact b.property (a.property.trans (hstep a.val b.val ⟨x, hxS, hxa, hxb⟩))

end RitzPk.Completion
