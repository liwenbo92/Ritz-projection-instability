import RitzPk.Completion.Public.PersistentGeometricHistory

/-! Survival of the original births. The separation condition is on
actual cells and permits shared faces. No shape factor is iterated. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set MeasureTheory
open scoped Classical

theorem parent_onto {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
    {U V : MappedMesh Ω} (S : Between k U V) : Function.Surjective S.parent := by
  intro i
  by_contra h
  have hn : volume (⋃ t, (U.T i).cell ∩ (V.T t).cell) = 0 := by
    apply measure_iUnion_null
    intro t
    have hne : i ≠ S.parent t := fun he => h ⟨t, he.symm⟩
    exact measure_mono_null (Set.inter_subset_inter_right _ (S.subset t)) (U.aeDisjoint hne)
  apply (Measure.measure_pos_of_nonempty_interior volume (U.interiorsNonempty i)).ne'
  refine measure_mono_null ?_ hn
  intro x hx
  have hxΩ : x ∈ closure (Ω : Set (E d)) := by
    rw [U.cover]
    exact mem_iUnion.mpr ⟨i, hx⟩
  rw [V.cover] at hxΩ
  obtain ⟨t, ht⟩ := mem_iUnion.mp hxΩ
  exact mem_iUnion.mpr ⟨t, hx, ht⟩

namespace GeometricRun
variable {n q k start gap : ℕ} {err : ℝ → ℝ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {W : Levels q err start gap} (Y : GeometricRun Ω A W)

/-- A new allocation may touch an old seed along a face. It may not
claim a positive-volume part of that seed as a new birth. -/
def Separated : Prop := ∀ i j, i < j →
    ∀ p ∈ range (Y.patch i).embed, ∀ t ∈ Y.ledger.fresh j,
      AEDisjoint volume ((Y.reference i).T p).cell ((Y.reference j).T t).cell

theorem no_reset (hs : Y.Separated) (i j : ℕ) (h : i ≤ j)
    (t : Fin (Y.reference j).n)
    (hborn : (Y.transitions.between i j h).parent t ∈ range (Y.patch i).embed) :
    (Y.ledger.origin j t).val = i := by
  apply le_antisymm
  · by_contra! hlt
    have hdis := hs i _ hlt _ hborn _ (Y.ledger.spec j t).1
    have hsub := (Y.transitions.between (Y.ledger.origin j t).val j
      (Nat.le_of_lt_succ (Y.ledger.origin j t).isLt)).subset t
    exact (Measure.measure_pos_of_nonempty_interior volume ((Y.reference j).interiorsNonempty t)).ne'
      (measure_mono_null (Set.subset_inter ((Y.transitions.between i j h).subset t) hsub) hdis)
  · exact le_of_not_gt fun hlt => (Y.ledger.spec j t).2.1 i h hlt (Y.inserted i hborn)

/-- Every old retained top cell has a descendant at every return. The
size proof uses its original unit cost and only the final physical lift. -/
theorem survives (hs : Y.Separated) (i j : ℕ) (h : i ≤ j)
    (p : Fin (Y.reference i).n) (hp : p ∈ range (Y.patch i).embed) :
    ∃ t : Fin (Y.reference j).n,
      (Y.transitions.between i j h).parent t = p ∧
      (Y.ledger.origin j t).val = i ∧
      H.minimumPrefactor * (dyadic (W.r j) / dyadic (W.r i)) *
        (dyadic (W.m i) * H.rho^(i+1)) ≤
          Metric.diam ((Y.mesh j).T (Y.physicalCell j t)).cell := by
  obtain ⟨t, ht⟩ := parent_onto (Y.transitions.between i j h) p
  have hi := Y.no_reset hs i j h t (ht.symm ▸ hp)
  refine ⟨t, ht, hi, ?_⟩
  have hbound := Y.ledger.descendant j t
  unfold Ledger.ancestor at hbound
  have hdep : ∀ l (hl : l ≤ j), l = i →
      H.descendantLower * (dyadic (W.r j) / dyadic (W.r l)) *
        Metric.diam ((Y.reference l).T ((Y.transitions.between l j hl).parent t)).cell =
      H.descendantLower * (dyadic (W.r j) / dyadic (W.r i)) *
        Metric.diam ((Y.reference i).T p).cell := by
    intro l hl heq
    subst l
    rw [ht]
  rw [hdep _ (Nat.le_of_lt_succ (Y.ledger.origin j t).isLt) hi] at hbound
  have hb : H.creationLower * (dyadic (W.m i) * H.rho^(i+1)) ≤
      Metric.diam ((Y.reference i).T p).cell := by
    obtain ⟨s, hs'⟩ := hp
    rw [← hs']
    exact (Y.patch i).diameter s
  have hr := div_pos (dyadic_pos (W.r j)) (dyadic_pos (W.r i))
  have hu := (mul_le_mul_of_nonneg_left hb (mul_pos H.descendantLower_pos hr).le).trans hbound
  rw [H.minimumPrefactor_eq]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hu H.liftLower_pos.le).trans
    (Y.physicalCellLower j t))
  exact le_of_eq (by ring)

/-- Literal third return. The two intervening parent links still lead
to the original seed, even in the presence of two later births. -/
theorem third_return (hs : Y.Separated) (p : Fin (Y.reference 0).n)
    (hp : p ∈ range (Y.patch 0).embed) :
    ∃ t : Fin (Y.reference 2).n,
      (Y.transitions.step 0).parent ((Y.transitions.step 1).parent t) = p ∧
      (Y.ledger.origin 2 t).val = 0 ∧
      H.minimumPrefactor * (dyadic (W.r 2) / dyadic (W.r 0)) *
        (dyadic (W.m 0) * H.rho) ≤ Metric.diam ((Y.mesh 2).T (Y.physicalCell 2 t)).cell := by
  obtain ⟨t, ht, hi, hd⟩ := Y.survives hs 0 2 (by decide) p hp
  refine ⟨t, ?_, hi, by simpa using hd⟩
  exact (parent_unique ((Y.transitions.step 0).trans (Y.transitions.step 1))
    (Y.transitions.between 0 2 (by decide)) t).trans ht

end GeometricRun
end RitzPk.Completion.Public.PolynomialHistory
