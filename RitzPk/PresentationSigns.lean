import RitzPk.PresentationExpressions

/-!
# A finite list of weak comparisons for the flattened boundary

At equality both half-space conditions must be preserved. This resolves
all original faces, including intersections of any number of facets.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open AffineExpressions Completion.HighDim.SourceRelative

def checks (a b : Expr (E d)) : Tests d :=
  a.tests ∪ b.tests ∪ a.pieces.product b.pieces

variable {T : Tests d} {x y : E d}

theorem pair_uniform (h : PreservesComparisons T x y) (q) (hq : q ∈ T) :
    UniformComparison ({x,y} : Set (E d)) q := by
  rcases le_total (q.1.eval x) (q.2.eval x) with hv|hv
  · left
    simp only [forall_mem_insert,mem_singleton_iff,forall_eq]
    exact ⟨hv,(h q hq).1 hv⟩
  · right
    simp only [forall_mem_insert,mem_singleton_iff,forall_eq]
    exact ⟨hv,(h q hq).2 hv⟩

theorem transfer (h : PreservesComparisons T x y) (a b : Expr (E d)) (hab : checks a b ⊆ T) :
    (a.eval x ≤ b.eval x → a.eval y ≤ b.eval y) ∧
    (b.eval x ≤ a.eval x → b.eval y ≤ a.eval y) := by
  obtain ⟨u,hu,heu⟩ := exists_piece_on a {x,y} (fun q hq =>
    pair_uniform h q (hab (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hq))))))
  obtain ⟨v,hv,hev⟩ := exists_piece_on b {x,y} (fun q hq =>
    pair_uniform h q (hab (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hq))))))
  rw [heu x (by simp),heu y (by simp),hev x (by simp),hev y (by simp)]
  exact h (u,v) (hab (Finset.mem_union.mpr (.inr (Finset.mem_product.mpr ⟨hu,hv⟩))))

theorem transfer_eq (h : PreservesComparisons T x y) (a b : Expr (E d)) (hab : checks a b ⊆ T)
    (he : a.eval x = b.eval x) : a.eval y = b.eval y :=
  le_antisymm ((transfer h a b hab).1 he.le) ((transfer h a b hab).2 he.ge)

structure TestsFor (L : Family d N) (Q : Family d d) (T : Tests d) : Prop where
  labels : familyTests L ⊆ T
  composite : familyTests Q ⊆ T
  faces : ∀ x y, PreservesComparisons T x y → ∀ σ, val L x ∈ face σ → val L y ∈ face σ
  fixed : ∀ x y, PreservesComparisons T x y → val Q x = x → val Q y = y

theorem tests_exist (L : Family d N) (Q : Family d d) : ∃ T, TestsFor L Q T := by
  obtain ⟨s,hs⟩ := expr_sum Finset.univ L
  let T₀ := checks s (literal 1)
  let T₁ := Finset.univ.biUnion (fun i => checks (L i) (literal 0))
  let T₂ := Finset.univ.biUnion (fun i => checks (Q i) (coord i))
  let T := familyTests L ∪ familyTests Q ∪ T₀ ∪ T₁ ∪ T₂
  have h₀ : checks s (literal 1) ⊆ T := by
    change T₀ ⊆ T
    unfold T
    exact fun _ h => by simp only [Finset.mem_union]; tauto
  have h₁ (i : Fin N) : checks (L i) (literal 0) ⊆ T := by
    intro a ha
    have h : a ∈ T₁ := Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩
    simp only [T,Finset.mem_union]; tauto
  have h₂ (i : Fin d) : checks (Q i) (coord i) ⊆ T := by
    intro a ha
    exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ha⟩))
  refine ⟨T,?_,?_,?_,?_⟩
  · intro a ha
    simp only [T,Finset.mem_union]; tauto
  · intro a ha
    simp only [T,Finset.mem_union]; tauto
  · intro x y h σ hx
    refine ⟨fun i => ?_,fun i hi => ?_,?_⟩
    · have hh := (transfer h _ _ (h₁ i)).2
      rw [literal_eval,literal_eval] at hh
      exact hh (hx.1 i)
    · have hh := transfer_eq h _ _ (h₁ i)
      rw [literal_eval,literal_eval] at hh
      exact hh (hx.2.1 i hi)
    · have hh := transfer_eq h _ _ h₀
      rw [literal_eval,literal_eval,hs,hs] at hh
      exact hh hx.2.2
  · intro x y h he
    ext i
    have hh := transfer_eq h _ _ (h₂ i)
    rw [coord_eval,coord_eval] at hh
    exact hh (congrArg (fun z : E d => z i) he)

theorem TestsFor.carriers {L : Family d N} {Q : Family d d}
    (hh : TestsFor L Q T) (h : PreservesComparisons T x y) (K : Finset (Finset (Fin N)))
    (hx : val L x ∈ carrier K) : val L y ∈ carrier K := by
  obtain ⟨σ,hσ,hs⟩ := mem_iUnion₂.mp hx
  exact face_subset hσ (hh.faces x y h σ hs)

end RitzPk.Presentation
