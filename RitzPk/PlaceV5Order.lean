import RitzPk.V05Faces
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def circuit (v : ι → E) (w : ι → ℝ) : Prop :=
  (∑ i, w i) = 0 ∧ (∑ i, w i • v i) = 0

def Legal (v : ι → E) (p : ι → ℕ) (s : Finset ι) : Prop :=
  ∀ w, circuit v w → (∀ i, i ∉ s → 0 ≤ w i) →
    ∀ i, (∀ j, p j < p i → w j = 0) → 0 ≤ w i

theorem Legal.mono {v : ι → E} {p : ι → ℕ} {s t : Finset ι} (h : Legal v p s)
    (ht : t ⊆ s) : Legal v p t :=
  fun w hw hn => h w hw (fun i hi => hn i (fun hi' => hi (ht hi')))

theorem choose_low (p : ι → ℕ) (inj : Function.Injective p)
    (S : Set (ι → ℝ)) (hc : IsCompact S) (hn : S.Nonempty) :
    ∃ w ∈ S, ∀ y ∈ S, ∀ i, (∀ j, p j < p i → w j = y j) → w i ≤ y i := by
  suffices h : ∀ n : ℕ, ∃ w ∈ S, ∀ y ∈ S, ∀ i, p i < n →
      (∀ j, p j < p i → w j = y j) → w i ≤ y i by
    obtain ⟨w,hw,hm⟩ := h (univ.sup p + 1)
    exact ⟨w,hw,fun y hy i => hm y hy i (Nat.lt_succ_of_le (le_sup (f:=p) (mem_univ i)))⟩
  intro n
  induction n with
  | zero => exact ⟨hn.choose,hn.choose_spec,fun _ _ _ h => by omega⟩
  | succ n ih =>
    obtain ⟨w,hw,hm⟩ := ih
    by_cases he : ∃ i, p i = n
    · obtain ⟨i,hi⟩ := he
      let T := {y : ι → ℝ | ∀ j, p j < n → w j = y j}
      have ht : IsClosed T := by
        simp only [T,Set.setOf_forall]
        exact isClosed_iInter fun j => isClosed_iInter fun _ =>
          isClosed_eq continuous_const (continuous_apply j)
      obtain ⟨x,hx,hmin⟩ := (hc.inter_right ht).exists_isMinOn
        ⟨w,hw,fun _ _ => rfl⟩ (continuous_apply i).continuousOn
      refine ⟨x,hx.1,?_⟩
      intro y hy j hj hp
      by_cases h : p j < n
      · rw [← hx.2 j h]
        exact hm y hy j h (fun a ha => (hx.2 a (ha.trans h)).trans (hp a ha))
      have hji := inj (show p j = p i by omega)
      subst j
      exact hmin (show y ∈ S ∩ T from ⟨hy,fun a ha =>
        (hx.2 a ha).trans (hp a (by omega))⟩)
    push Not at he
    exact ⟨w,hw,fun y hy j hj => hm y hy j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) (he j))⟩

theorem Legal.unique {v : ι → E} {p : ι → ℕ} {s t : Finset ι}
    (hs : Legal v p s) (ht : Legal v p t) {w : ι → ℝ} (hw : circuit v w)
    (ha : ∀ i, i ∉ s → 0 ≤ w i) (hb : ∀ i, i ∉ t → w i ≤ 0) :
    ∀ i, w i = 0 := by
  have hn : circuit v (-w) := by
    simp [circuit,neg_smul,sum_neg_distrib,hw.1,hw.2]
  intro i
  induction i using WellFounded.induction (measure p).wf with
  | h i ih =>
    have h₁ := hs w hw ha i ih
    have h₂ := ht (-w) hn (fun j hj => neg_nonneg.mpr (hb j hj)) i
      (fun j hj => by simp only [Pi.neg_apply,ih j hj,neg_zero])
    exact le_antisymm (neg_nonneg.mp h₂) h₁

end RitzPk.CornerV5.Placing
