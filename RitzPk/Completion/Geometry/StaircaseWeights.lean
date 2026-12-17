import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Ordered staircase simplices of a prism

Fix a common order on base vertices. For a point (w,t) in the product
of a barycentric simplex and the unit interval, fill the upper layer
from the first vertex up to total mass t. The pivot may be ambiguous
when the point lies in a common face. The entire split is unique.
Restriction along an order embedding drops zero-weight base vertices
without changing either layer of weights.
-/
set_option autoImplicit false
noncomputable section

namespace RitzPk.Completion.Geometry.Staircase
open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [LinearOrder α]
    {w l u l' u' : α → ℝ} {t : ℝ}

/-- The top vertices lie weakly before the bottom vertices. -/
structure IsSplit (w : α → ℝ) (t : ℝ) (l u : α → ℝ) : Prop where
  lower_nonneg : ∀ i, 0 ≤ l i
  upper_nonneg : ∀ i, 0 ≤ u i
  total : ∀ i, l i + u i = w i
  slice : ∑ i, u i = t
  ordered : ∀ i j, i < j → l i = 0 ∨ u j = 0

/-- Vertices allowed at pivot p are upper i for i ≤ p and lower i for
p ≤ i. Both layers of p are allowed. -/
structure AtPivot (p : α) (l u : α → ℝ) : Prop where
  lower : ∀ i, i < p → l i = 0
  upper : ∀ i, p < i → u i = 0

theorem AtPivot.ordered {p : α} (h : AtPivot p l u) (i j : α) (hij : i < j) :
    l i = 0 ∨ u j = 0 := by
  rcases lt_or_ge i p with hi | hi
  · exact Or.inl (h.lower i hi)
  · exact Or.inr (h.upper j (hi.trans_lt hij))

def before (w : α → ℝ) (p : α) : ℝ :=
  ∑ i ∈ univ.filter (fun i => i < p), w i

def through (w : α → ℝ) (p : α) : ℝ :=
  ∑ i ∈ univ.filter (fun i => i ≤ p), w i

theorem through_eq (w : α → ℝ) (p : α) : through w p = before w p + w p := by
  have hset : univ.filter (fun i => i ≤ p) = insert p (univ.filter (fun i => i < p)) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    exact ⟨fun h => (eq_or_lt_of_le h),fun h => h.elim le_of_eq le_of_lt⟩
  unfold through before
  rw [hset,sum_insert (by simp),add_comm]

/-- A first cumulative sum reaching t exists, also for t = 0, t = 1
and for weights with gaps in their support. -/
theorem exists_cut (hs : ∑ i, w i = 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p, before w p ≤ t ∧ t ≤ before w p + w p := by
  have hne : (univ : Finset α).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hs
    exact zero_ne_one hs
  let C := univ.filter (fun i => t ≤ through w i)
  have hC : C.Nonempty := by
    let q := (univ : Finset α).max' hne
    have hall : univ.filter (fun i => i ≤ q) = univ := by
      ext i
      exact ⟨fun _ => mem_univ i,fun hi => mem_filter.mpr ⟨hi,le_max' _ _ hi⟩⟩
    refine ⟨q,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    rw [through,hall,hs]
    exact ht.2
  let p := C.min' hC
  have hp : t ≤ through w p := (mem_filter.mp (min'_mem C hC)).2
  refine ⟨p,?_,by rwa [← through_eq]⟩
  let P := univ.filter (fun i => i < p)
  by_cases hP : P.Nonempty
  · let q := P.max' hP
    have hqp : q < p := (mem_filter.mp (max'_mem P hP)).2
    have hset : univ.filter (fun i => i ≤ q) = P := by
      ext i
      constructor
      · intro hi
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_lt hqp⟩
      · intro hi
        exact mem_filter.mpr ⟨mem_univ _,le_max' P i hi⟩
    have hq : through w q = before w p := by
      unfold through before
      rw [hset]
    rw [← hq]
    exact le_of_not_gt (fun h => (not_le_of_gt hqp)
      (min'_le C q (mem_filter.mpr ⟨mem_univ _,h.le⟩)))
  · change (∑ i ∈ P, w i) ≤ t
    rw [not_nonempty_iff_eq_empty.mp hP,sum_empty]
    exact ht.1

/-- The upper coordinates are linear in (w,t) on the staircase with
this pivot. The lower coordinates are the complementary masses. -/
def top (w : α → ℝ) (t : ℝ) (p i : α) : ℝ :=
  (if i < p then w i else 0) + (if i = p then t - before w p else 0)

def bottom (w : α → ℝ) (t : ℝ) (p i : α) : ℝ := w i - top w t p i

theorem top_sum (w : α → ℝ) (t : ℝ) (p : α) : ∑ i, top w t p i = t := by
  unfold top
  rw [sum_add_distrib,← sum_filter]
  have hsingle : (∑ i : α, if i = p then t - before w p else 0) = t - before w p := by
    simp
  rw [hsingle]
  change before w p + (t - before w p) = t
  ring

theorem canonical_pivot (w : α → ℝ) (t : ℝ) (p : α) :
    AtPivot p (bottom w t p) (top w t p) := by
  constructor
  · intro i hi
    simp [bottom,top,hi,hi.ne]
  · intro i hi
    simp [top,not_lt_of_ge hi.le,hi.ne']

/-- Signed uniqueness at one pivot needs neither positivity nor
normalization. Thus the same calculation applies to linear relations. -/
theorem AtPivot.unique {p : α} (h : AtPivot p l u) (h' : AtPivot p l' u')
    (htot : ∀ i, l i + u i = l' i + u' i) (hs : ∑ i, u i = ∑ i, u' i) :
    l = l' ∧ u = u' := by
  have ha (i : α) (hi : i ≠ p) : u i = u' i := by
    rcases lt_or_gt_of_ne hi with hip | hpi
    · simpa only [h.lower i hip,h'.lower i hip,zero_add] using htot i
    · exact (h.upper i hpi).trans (h'.upper i hpi).symm
  have hp : u p = u' p := by
    have hsum : ∑ i, (u i - u' i) = 0 := by rw [sum_sub_distrib,hs,sub_self]
    rw [sum_eq_single p (fun i _ hi => sub_eq_zero.mpr (ha i hi))
      (fun hn => (hn (mem_univ p)).elim)] at hsum
    exact sub_eq_zero.mp hsum
  have he : u = u' := by
    funext i
    by_cases hi : i = p
    · exact hi.symm ▸ hp
    · exact ha i hi
  refine ⟨?_,he⟩
  funext i
  have hi := htot i
  rw [he] at hi
  exact add_right_cancel hi

theorem AtPivot.coordinates {p : α} (h : AtPivot p l u)
    (htot : ∀ i, l i + u i = w i) (hs : ∑ i, u i = t) :
    l = bottom w t p ∧ u = top w t p :=
  h.unique (canonical_pivot w t p)
    (fun i => (htot i).trans (sub_add_cancel (w i) (top w t p i)).symm)
    (hs.trans (top_sum w t p).symm)

theorem canonical_split (hw : ∀ i, 0 ≤ w i) {p : α}
    (hp : before w p ≤ t) (hp' : t ≤ before w p + w p) :
    IsSplit w t (bottom w t p) (top w t p) := by
  have hinterval (i : α) : 0 ≤ top w t p i ∧ top w t p i ≤ w i := by
    rcases lt_trichotomy i p with hi | hi | hi
    · simp [top,hi,hi.ne,hw i]
    · have he : top w t p p = t - before w p := by simp [top]
      rw [hi,he]
      exact ⟨sub_nonneg.mpr hp,by linarith⟩
    · simp [top,not_lt_of_ge hi.le,hi.ne',hw i]
  exact ⟨fun i => sub_nonneg.mpr (hinterval i).2,fun i => (hinterval i).1,
    fun i => sub_add_cancel _ _,top_sum w t p,(canonical_pivot w t p).ordered⟩

theorem exists_split (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∃ l u, IsSplit w t l u ∧ ∃ p, AtPivot p l u := by
  obtain ⟨p,hp,hp'⟩ := exists_cut hs ht
  exact ⟨_,_,canonical_split hw hp hp',p,canonical_pivot w t p⟩

/-- If one split had more mass at vertex i, a compensating deficit at
some j would violate one of the two support orders. -/
theorem IsSplit.upper_le (h : IsSplit w t l u) (h' : IsSplit w t l' u') (i : α) :
    u i ≤ u' i := by
  by_contra! hi
  have hother : ∃ j, u j < u' j := by
    by_contra! hn
    have hlt : ∑ j, u' j < ∑ j, u j :=
      sum_lt_sum (fun j _ => hn j) ⟨i,mem_univ _,hi⟩
    rw [h.slice,h'.slice] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨j,hj⟩ := hother
  rcases lt_trichotomy i j with hij | rfl | hji
  · rcases h'.ordered i j hij with he | he
    · linarith [h.total i,h'.total i,h.lower_nonneg i]
    · linarith [h.upper_nonneg j]
  · exact (not_lt_of_ge hi.le) hj
  · rcases h.ordered j i hji with he | he
    · linarith [h.total j,h'.total j,h'.lower_nonneg j]
    · linarith [h'.upper_nonneg i]

theorem IsSplit.unique (h : IsSplit w t l u) (h' : IsSplit w t l' u') :
    l = l' ∧ u = u' := by
  have he : u = u' := funext fun i => le_antisymm (h.upper_le h' i) (h'.upper_le h i)
  refine ⟨funext fun i => ?_,he⟩
  exact add_right_cancel ((h.total i).trans ((h'.total i).symm.trans
    (congrArg (fun a => l' i + a) (congrFun he i).symm)))

theorem IsSplit.exists_pivot (h : IsSplit w t l u) (hs : ∑ i, w i = 1) :
    ∃ p, AtPivot p l u := by
  have hw (i : α) : 0 ≤ w i := (add_nonneg (h.lower_nonneg i) (h.upper_nonneg i)).trans_eq
    (h.total i)
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← h.slice]
    refine ⟨sum_nonneg (fun i _ => h.upper_nonneg i),?_⟩
    rw [← hs]
    exact sum_le_sum (fun i _ => (le_add_of_nonneg_left (h.lower_nonneg i)).trans_eq (h.total i))
  obtain ⟨l',u',h',p,hp⟩ := exists_split hw hs ht
  obtain ⟨rfl,rfl⟩ := h.unique h'
  exact ⟨p,hp⟩

theorem IsSplit.zero (h : IsSplit w t l u) {i : α} (hi : w i = 0) :
    l i = 0 ∧ u i = 0 := by
  have hsum := (h.total i).trans hi
  constructor <;> linarith [h.lower_nonneg i,h.upper_nonneg i]

theorem IsSplit.mass (h : IsSplit w t l u) (hs : ∑ i, w i = 1) :
    (∑ i, l i) + (∑ i, u i) = 1 := by
  rw [← sum_add_distrib]
  simpa only [h.total] using hs

theorem IsSplit.at_zero (h : IsSplit w 0 l u) : l = w ∧ u = 0 := by
  have h' : IsSplit w 0 w 0 := by
    refine ⟨fun i => (add_nonneg (h.lower_nonneg i) (h.upper_nonneg i)).trans_eq
      (h.total i),fun _ => le_rfl,fun i => add_zero _,?_,fun _ _ _ => Or.inr rfl⟩
    simp
  exact h.unique h'

theorem IsSplit.at_one (h : IsSplit w 1 l u) (hs : ∑ i, w i = 1) :
    l = 0 ∧ u = w := by
  have h' : IsSplit w 1 0 w :=
    ⟨fun _ => le_rfl,fun i => (add_nonneg (h.lower_nonneg i) (h.upper_nonneg i)).trans_eq
      (h.total i),fun i => zero_add _,hs,fun _ _ _ => Or.inl rfl⟩
  exact h.unique h'

/-- The rank inequalities describe exactly the closed staircase cells. -/
theorem IsSplit.atPivot_iff (h : IsSplit w t l u) (p : α) :
    AtPivot p l u ↔ before w p ≤ t ∧ t ≤ before w p + w p := by
  constructor
  · intro hp
    have hu : u p = t - before w p := by
      rw [(hp.coordinates h.total h.slice).2]
      simp [top]
    constructor <;> linarith [h.total p,h.lower_nonneg p,h.upper_nonneg p]
  · rintro ⟨hp,hp'⟩
    have hw (i : α) : 0 ≤ w i :=
      (add_nonneg (h.lower_nonneg i) (h.upper_nonneg i)).trans_eq (h.total i)
    obtain ⟨hl,hu⟩ := h.unique (canonical_split hw hp hp')
    rw [hl,hu]
    exact canonical_pivot w t p

/-- Distant pivots meet only where all intervening base weights vanish
and the cut takes precisely the common cumulative value. -/
theorem IsSplit.common_cut (h : IsSplit w t l u) {p q : α} (hpq : p < q)
    (hp : AtPivot p l u) (hq : AtPivot q l u) :
    t = through w p ∧ t = before w q ∧ ∀ i, p < i → i < q → w i = 0 := by
  have hu (i : α) (hi : AtPivot i l u) : u i = t - before w i := by
    rw [(hi.coordinates h.total h.slice).2]
    simp [top]
  refine ⟨?_,?_,?_⟩
  · rw [through_eq]
    linarith [hu p hp,h.total p,hq.lower p hpq]
  · linarith [hu q hq,hp.upper q hpq]
  · intro i hpi hiq
    rw [← h.total i,hp.upper i hpi,hq.lower i hiq,add_zero]

/-- With a common global order, an order embedding of any subface
preserves all weights provided omitted base vertices have zero weight.
The omitted upper and lower entries vanish separately by IsSplit.zero. -/
theorem IsSplit.pullback (h : IsSplit w t l u)
    {β : Type*} [Fintype β] [LinearOrder β] (e : β ↪o α)
    (hz : ∀ i, i ∉ Set.range e → w i = 0) :
    IsSplit (w ∘ e) t (l ∘ e) (u ∘ e) := by
  refine ⟨fun i => h.lower_nonneg _,fun i => h.upper_nonneg _,fun i => h.total _,
    ?_,fun i j hij => h.ordered _ _ (e.strictMono hij)⟩
  calc
    ∑ i, (u ∘ e) i = ∑ i ∈ univ.image e, u i := by
      refine sum_bij (fun i _ => e i) (fun i hi => mem_image_of_mem _ hi)
        (fun _ _ _ _ he => e.injective he) ?_ (fun _ _ => rfl)
      intro i hi
      obtain ⟨j, hj, he⟩ := mem_image.mp hi
      exact ⟨j,hj,he⟩
    _ = ∑ i, u i := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      exact (h.zero (hz i (fun ⟨j,hj⟩ => hi (mem_image.mpr ⟨j,mem_univ _,hj⟩)))).2
    _ = t := h.slice

/-- The same subface may sit in two different ordered bases. Equality
of its barycentric coordinates and the same height force identical
weights on all lifted subface vertices. -/
theorem IsSplit.shared (h : IsSplit w t l u)
    {β γ : Type*} [Fintype β] [LinearOrder β] [Fintype γ] [LinearOrder γ]
    {v a b : γ → ℝ} (h' : IsSplit v t a b) (e : β ↪o α) (f : β ↪o γ)
    (hz : ∀ i, i ∉ Set.range e → w i = 0)
    (hz' : ∀ j, j ∉ Set.range f → v j = 0)
    (he : ∀ i, w (e i) = v (f i)) :
    l ∘ e = a ∘ f ∧ u ∘ e = b ∘ f := by
  have he' : w ∘ e = v ∘ f := funext he
  have hp := h.pullback e hz
  rw [he'] at hp
  exact hp.unique (h'.pullback f hz')

end RitzPk.Completion.Geometry.Staircase
