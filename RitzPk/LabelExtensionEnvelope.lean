import RitzPk.LabelExtensionPlanes

/-! Finite envelopes as literal expressions. A maximum dominates the datum
on its entire domain and touches it on one graph piece. Taking the minimum
over pieces gives an exact extension. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LabelExtension

open RitzMain.Analysis.Sobolev Set AffineExpressions
open scoped NNReal Classical

variable {d : ℕ}

theorem maximum_expression (A : Finset (Form (E d))) (hne : A.Nonempty)
    {K : ℝ≥0} (hl : ∀ φ ∈ A, LipschitzWith K φ.eval) :
    ∃ e : Expr (E d), LipschitzWith K e.eval ∧
      ∀ (x : E d) (u : ℝ), e.eval x ≤ u ↔ ∀ φ ∈ A, φ.eval x ≤ u := by
  induction A using Finset.induction_on with
  | empty => simp at hne
  | @insert φ A _ ih =>
    have hp := hl φ (Finset.mem_insert_self _ _)
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact ⟨.leaf φ, hp, fun _ _ => by simp [Expr.eval]⟩
    obtain ⟨e, he, h⟩ := ih hA (fun ψ hψ => hl ψ (Finset.mem_insert_of_mem hψ))
    refine ⟨.maximum (.leaf φ) e, ?_, ?_⟩
    · simpa only [max_self, Expr.eval] using hp.max he
    · intro x u
      simp only [Expr.eval, max_le_iff, h, Finset.forall_mem_insert]

private def Fits (S : Set (E d)) (f : E d → ℝ) (K : ℝ≥0)
    (T : Set (E d × ℝ)) (e : Expr (E d)) : Prop :=
  LipschitzWith K e.eval ∧ (∀ x ∈ S, f x ≤ e.eval x) ∧
    ∀ z ∈ T, e.eval z.1 ≤ z.2

private theorem fits_union {S : Set (E d)} {f : E d → ℝ} {K : ℝ≥0}
    {U V : Set (E d × ℝ)} {e g : Expr (E d)}
    (he : Fits S f K U e) (hg : Fits S f K V g) :
    Fits S f K (U ∪ V) (.minimum e g) := by
  refine ⟨?_, fun x hx => le_min (he.2.1 x hx) (hg.2.1 x hx), ?_⟩
  · simpa only [max_self, Expr.eval] using he.1.min hg.1
  · intro z hz
    rcases hz with h | h
    · exact (min_le_left _ _).trans (he.2.2 z h)
    · exact (min_le_right _ _).trans (hg.2.2 z h)

private theorem fits_sUnion {S : Set (E d)} {f : E d → ℝ} {K : ℝ≥0}
    (D : Set (Set (E d × ℝ))) (hf : D.Finite) (hne : (⋃₀ D).Nonempty)
    (piece : ∀ T ∈ D, T.Nonempty → ∃ e, Fits S f K T e) :
    ∃ e, Fits S f K (⋃₀ D) e := by
  induction D, hf using Set.Finite.induction_on with
  | empty => simp at hne
  | @insert T D _ _ ih =>
    rw [sUnion_insert] at hne ⊢
    have hh := fun V hV => piece V (mem_insert_of_mem T hV)
    rcases T.eq_empty_or_nonempty with rfl | hT
    · rw [empty_union] at hne ⊢
      exact ih hne hh
    obtain ⟨e, he⟩ := piece T (mem_insert T D) hT
    rcases (⋃₀ D).eq_empty_or_nonempty with heq | hD
    · rw [heq, union_empty]
      exact ⟨e, he⟩
    obtain ⟨g, hg⟩ := ih hD hh
    exact ⟨_, fits_union he hg⟩

/-- The common dimension constant is valid for every cell of every
finite polyhedral graph, without any lower-dimensional shape condition. -/
theorem extend_of_polytope {C L : ℝ≥0} (Q : Finset (E d))
    (hin : ∀ a : E d, ‖a‖ ≤ 1 → a ∈ convexHull ℝ (Q : Set (E d)))
    (hout : ∀ a ∈ convexHull ℝ (Q : Set (E d)), ‖a‖ ≤ (C : ℝ))
    {S : Set (E d)} {f : E d → ℝ} (hs : S.Nonempty) (hL : 0 < L)
    (hg : Polyhedral S f) (hf : LipschitzOnWith L f S) :
    ∃ e : Expr (E d), EqOn e.eval f S ∧ LipschitzWith (C * L) e.eval := by
  obtain ⟨D, hd, he, hc⟩ := hg
  have hne : (⋃₀ D).Nonempty := he ▸ hs.image (fun x => (x, f x))
  have piece (T : Set (E d × ℝ)) (ht : T ∈ D) (hneT : T.Nonempty) :
      ∃ e, Fits S f (C*L) T e := by
    obtain ⟨V, rfl⟩ := hc T ht
    have hi : convexHull ℝ (V : Set (E d × ℝ)) ⊆ (fun x => (x, f x)) '' S := by
      rw [he]
      exact subset_sUnion_of_mem ht
    obtain ⟨A, hl, hu, hw⟩ := finite_planes Q hin hout hL hf V
      (convexHull_nonempty_iff.mp hneT) hi
    obtain ⟨x, hx⟩ := hs
    obtain ⟨φ, hφ, _⟩ := hw x hx
    obtain ⟨e, hK, hmax⟩ := maximum_expression A ⟨φ, hφ⟩ hl
    refine ⟨e, hK, ?_, ?_⟩
    · intro y hy
      obtain ⟨ψ, hψ, h⟩ := hw y hy
      exact h.trans ((hmax y (e.eval y)).mp le_rfl ψ hψ)
    · intro z hz
      exact (hmax z.1 z.2).mpr (fun ψ hψ => hu ψ hψ z hz)
  obtain ⟨e, hl, hlo, hup⟩ := fits_sUnion D hd hne piece
  refine ⟨e, ?_, hl⟩
  intro x hx
  have hx' : (x, f x) ∈ ⋃₀ D := he ▸ mem_image_of_mem (fun y => (y, f y)) hx
  exact le_antisymm (hup _ hx') (hlo _ hx)

end RitzPk.LabelExtension
