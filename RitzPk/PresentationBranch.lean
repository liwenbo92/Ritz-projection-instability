import RitzPk.PresentationSigns

/-!
# Resolve the forward affine branches as well as the inverse labels

A single affine formula on the entire image of a resolved face will
keep lower dimensional seams from acquiring new full facets.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open AffineExpressions Completion.HighDim.SourceRelative

theorem sign_expr {a b : Expr (E d)} {S : Set (E d)}
    (h : ∀ q ∈ checks a b, UniformComparison S q) :
    (∀ x ∈ S, a.eval x ≤ b.eval x) ∨ (∀ x ∈ S, b.eval x ≤ a.eval x) := by
  obtain ⟨u,hu,heu⟩ := exists_piece_on a S (fun q hq =>
    h q (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hq)))))
  obtain ⟨v,hv,hev⟩ := exists_piece_on b S (fun q hq =>
    h q (Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hq)))))
  rcases h (u,v) (Finset.mem_union.mpr (.inr (Finset.mem_product.mpr ⟨hu,hv⟩))) with hp|hp
  · exact Or.inl (fun x hx => by rw [heu x hx,hev x hx]; exact hp x hx)
  · exact Or.inr (fun x hx => by rw [heu x hx,hev x hx]; exact hp x hx)

theorem branch_tests (L : Family d N) (P : Family N d) (Q : Family d d) :
    ∃ T, TestsFor L Q T ∧ ∀ S, (∀ q ∈ T, UniformComparison S q) →
      ∃ a : E N →ᵃ[ℝ] E d, EqOn (val P) a (val L '' S) := by
  obtain ⟨T,hT⟩ := tests_exist L Q
  choose f hf using fun a : Form (E N) => expr_comp L (.leaf a)
  let U := (familyTests P).biUnion (fun q => checks (f q.1) (f q.2))
  have hsub : T ⊆ T ∪ U := Finset.subset_union_left
  have hweak (x y) (h : PreservesComparisons (T ∪ U) x y) : PreservesComparisons T x y :=
    fun q hq => h q (hsub hq)
  refine ⟨T ∪ U,⟨hT.labels.trans hsub,hT.composite.trans hsub,
    fun x y h => hT.faces x y (hweak x y h),fun x y h => hT.fixed x y (hweak x y h)⟩,?_⟩
  intro S hS
  apply affine_val
  intro q hq
  have hu : ∀ t ∈ checks (f q.1) (f q.2), UniformComparison S t := fun t ht =>
    hS t (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨q,hq,ht⟩)))
  rcases sign_expr hu with h|h
  · left
    rintro _ ⟨x,hx,rfl⟩
    simpa only [hf,Expr.eval] using h x hx
  · right
    rintro _ ⟨x,hx,rfl⟩
    simpa only [hf,Expr.eval] using h x hx

end RitzPk.Presentation
