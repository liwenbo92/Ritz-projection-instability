import RitzPk.Completion.Public.RegularSmoothStep

/-!
# One degree schedule for countably many derivative bounds

For each level p, use the largest degree at most p passing all the
tests up to that degree, or degree two if there is no such choice.
Each fixed order is covered eventually because that order itself
eventually qualifies as a candidate. The remaining prefix is finite.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open Filter
open scoped Classical BigOperators

theorem smooth_schedule (Good : ℕ → ℕ → ℕ → ℝ → Prop)
    (mono : ∀ p n r {B C}, B ≤ C → Good p n r B → Good p n r C)
    (early : ∀ p n r, 2 ≤ n → 2 ≤ r → ∃ C : ℝ, 0 < C ∧ Good p n r C)
    (late : ∀ r, 2 ≤ r → ∃ B : ℝ, 0 < B ∧ ∀ n, r ≤ n → ∀ᶠ p in atTop, Good p n r B) :
    ∃ f : ℕ → ℕ, (∀ p, 2 ≤ f p) ∧ ∃ H : ℕ → ℝ, (∀ r, 0 < H r) ∧
      ∀ p r, 2 ≤ r → Good p (f p) r (H r) := by
  classical
  have hfixed (r : ℕ) : ∃ B : ℝ, 0 < B ∧
      ∀ n, r ≤ n → ∀ᶠ p in atTop, 2 ≤ r → Good p n r B := by
    by_cases hr : 2 ≤ r
    · obtain ⟨B,hB,h⟩ := late r hr
      exact ⟨B,hB,fun n hn => (h n hn).mono (fun _ hp _ => hp)⟩
    exact ⟨1,zero_lt_one,fun _ _ => Eventually.of_forall (fun _ h => (hr h).elim)⟩
  choose B hB h using hfixed
  let admissible (p n : ℕ) : Prop := 2 ≤ n ∧ ∀ r, 2 ≤ r → r ≤ n → Good p n r (B r)
  letI decidableAdmissible : ∀ p, DecidablePred (admissible p) :=
    fun _ _ => Classical.propDecidable _
  let S (p : ℕ) := (Finset.range (p+1)).filter (admissible p)
  let f (p : ℕ) := if e : (S p).Nonempty then (S p).max' e else 2
  have hmem (p : ℕ) (e : (S p).Nonempty) : f p ∈ S p := by
    unfold f
    rw [dif_pos e]
    exact Finset.max'_mem _ _
  have hf (p : ℕ) : 2 ≤ f p := by
    by_cases e : (S p).Nonempty
    · exact (Finset.mem_filter.mp (hmem p e)).2.1
    simp only [f,dif_neg e,le_refl]
  have htail (r : ℕ) (hr : 2 ≤ r) : ∀ᶠ p in atTop, Good p (f p) r (B r) := by
    have hall : ∀ᶠ p in atTop, ∀ j : Fin (r+1), 2 ≤ j.val → Good p r j.val (B j.val) :=
      eventually_all.mpr fun j => h j.val r (Nat.le_of_lt_succ j.isLt)
    filter_upwards [eventually_ge_atTop r,hall] with p hp htest
    have hm : r ∈ S p := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp),hr,
        fun j hj hjr => htest ⟨j,Nat.lt_succ_of_le hjr⟩ hj⟩
    have e : (S p).Nonempty := ⟨r,hm⟩
    have hrf : r ≤ f p := by
      unfold f
      rw [dif_pos e]
      apply Finset.le_max'
      exact hm
    exact (Finset.mem_filter.mp (hmem p e)).2.2 r hr hrf
  have hbound (r : ℕ) : ∃ H : ℝ, 0 < H ∧ ∀ p, 2 ≤ r → Good p (f p) r H := by
    by_cases hr : 2 ≤ r
    · obtain ⟨N,hN⟩ := eventually_atTop.mp (htail r hr)
      choose C hC hc using fun p => early p (f p) r (hf p) hr
      have hs : 0 ≤ ∑ p ∈ Finset.range N, C p := Finset.sum_nonneg (fun p _ => (hC p).le)
      refine ⟨B r + ∑ p ∈ Finset.range N, C p,add_pos_of_pos_of_nonneg (hB r) hs,?_⟩
      intro p _
      by_cases hp : N ≤ p
      · exact mono p _ _ (le_add_of_nonneg_right hs) (hN p hp)
      have hsum := Finset.single_le_sum (f := C) (fun q _ => (hC q).le)
        (Finset.mem_range.mpr (lt_of_not_ge hp))
      exact mono p _ _ (hsum.trans (le_add_of_nonneg_left (hB r).le)) (hc p)
    exact ⟨1,zero_lt_one,fun _ h => (hr h).elim⟩
  choose H hH hh using hbound
  exact ⟨f,hf,H,hH,fun p r => hh r p⟩

end RitzPk.Completion.Public.FilteredLift
