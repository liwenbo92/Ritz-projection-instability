import RitzMain.Realization.ScaleSelection
import RitzMain.Geometry.GridReferenceComplex

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Transition
open RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry.OrderedRefinement Set
open scoped Classical

abbrev Addr (d k : ℕ) := Fin d → Fin (2^k)
abbrev Point (d : ℕ) := Fin d → ℝ

def scale (k : ℕ) : ℝ := ((2^k : ℕ) : ℝ)

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

theorem scale_succ (k : ℕ) : scale (k+1) = 2 * scale k := by
  simp [scale, pow_succ, mul_comm]

theorem inv_scale (k : ℕ) : (scale k)⁻¹ = dyadic k := by
  simp [scale, dyadic, one_div, inv_pow]

theorem scale_dyadic (k : ℕ) : scale k * dyadic k = 1 := by
  rw [← inv_scale, mul_inv_cancel₀ (scale_pos k).ne']

variable {d k l a b : ℕ}

def box (v : Addr d k) : Set (Point d) :=
  {x | ∀ i, (v i : ℝ) ≤ scale k * x i ∧ scale k * x i ≤ (v i : ℝ) + 1}

def inner (v : Addr d k) : Set (Point d) :=
  {x | ∀ i, (v i : ℝ) < scale k * x i ∧ scale k * x i < (v i : ℝ) + 1}

theorem inner_subset (v : Addr d k) : inner v ⊆ box v :=
  fun _ hx i => ⟨(hx i).1.le, (hx i).2.le⟩

theorem box_subset (v : Addr d k) : box v ⊆ unitCube d := by
  intro x hx i
  have hp := scale_pos k
  have hu : (v i : ℝ) + 1 ≤ scale k := by
    unfold scale
    exact_mod_cast Nat.succ_le_of_lt (v i).isLt
  have hl : (0 : ℝ) ≤ v i := Nat.cast_nonneg _
  constructor
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_zero]
    exact hl.trans (hx i).1
  · apply (mul_le_mul_iff_right₀ hp).mp
    rw [mul_one]
    exact (hx i).2.trans hu

theorem box_cover (k : ℕ) {x : Point d} (hx : x ∈ unitCube d) :
    ∃ v : Addr d k, x ∈ box v := by
  have hn : 0 < (2^k : ℕ) := by positivity
  refine ⟨gridIndex (2^k) hn x, ?_⟩
  intro i
  have hf := gridFraction_bounds (2^k) hn (hx i).1 (hx i).2
  unfold gridFraction at hf
  change (gridBase (2^k) (x i) : ℝ) ≤ ((2^k : ℕ) : ℝ) * x i ∧
    ((2^k : ℕ) : ℝ) * x i ≤ (gridBase (2^k) (x i) : ℝ) + 1
  constructor <;> linarith [hf.1,hf.2]

/-- The minimum number of complete boxes up to each outer wall. -/
def Deep (v : Addr d k) (m : ℕ) : Prop :=
  ∀ i, m ≤ (v i).val ∧ (v i).val + 1 + m ≤ 2^k

theorem Deep.mono {v : Addr d k} {m n : ℕ} (hv : Deep v m) (h : n ≤ m) :
    Deep v n := by
  intro i
  have := hv i
  omega

/-- An interior point condition, expressed at the current grid scale.
Using both signed distances avoids a choice of the nearest wall. -/
def Clear (k : ℕ) (c : ℝ) (x : Point d) : Prop :=
  ∀ i, c ≤ scale k * x i ∧ scale k * x i + c ≤ scale k

def StrictClear (k : ℕ) (c : ℝ) (x : Point d) : Prop :=
  ∀ i, c < scale k * x i ∧ scale k * x i + c < scale k

theorem Deep.clear {v : Addr d k} {m : ℕ} {x : Point d} (h : Deep v m) (hx : x ∈ box v) :
    Clear k m x := by
  intro i
  have h₁ : (m : ℝ) ≤ v i := by exact_mod_cast (h i).1
  have h₂ : (v i : ℝ) + 1 + m ≤ scale k := by unfold scale; exact_mod_cast (h i).2
  exact ⟨h₁.trans (hx i).1, by linarith only [h₂,(hx i).2]⟩

theorem Deep.strict {v : Addr d k} {m : ℕ} {x : Point d} (h : Deep v m) (hx : x ∈ inner v) :
    StrictClear k m x := by
  intro i
  have h₁ : (m : ℝ) ≤ v i := by exact_mod_cast (h i).1
  have h₂ : (v i : ℝ) + 1 + m ≤ scale k := by unfold scale; exact_mod_cast (h i).2
  exact ⟨h₁.trans_lt (hx i).1, by linarith only [h₂,(hx i).2]⟩

theorem StrictClear.deep {v : Addr d k} {m : ℕ} {x : Point d}
    (h : StrictClear k m x) (hx : x ∈ box v) : Deep v m := by
  intro i
  have h₁ : (m : ℝ) < (v i : ℝ) + 1 := (h i).1.trans_le (hx i).2
  have h₂ : (v i : ℝ) + m < scale k := by linarith only [(h i).2,(hx i).1]
  have h₁' : m < (v i).val + 1 := by exact_mod_cast h₁
  have h₂' : (v i).val + m < 2^k := by unfold scale at h₂; exact_mod_cast h₂
  omega

theorem Clear.doubled {x : Point d} {c : ℝ} (h : Clear k c x) : Clear (k+1) (2*c) x := by
  intro i
  rw [scale_succ]
  constructor <;> linarith only [(h i).1,(h i).2]

theorem StrictClear.doubled {x : Point d} {c : ℝ} (h : StrictClear k c x) :
    StrictClear (k+1) (2*c) x := by
  intro i
  rw [scale_succ]
  constructor <;> linarith only [(h i).1,(h i).2]

theorem Clear.weaken {x : Point d} {c e : ℝ} (h : Clear k c x) (he : e < c) :
    StrictClear k e x := by
  intro i
  exact ⟨he.trans_le (h i).1,by linarith only [he,(h i).2]⟩

theorem StrictClear.finer {x : Point d} (h : StrictClear k 2 x) (hl : k ≤ l) :
    StrictClear l 2 x := by
  induction l, hl using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    intro i
    have hh := ih.doubled i
    constructor <;> linarith only [hh.1,hh.2]

/-- Precisely the surviving nodes of the recursive wall splitting rule. -/
structure Leaf (a b : ℕ) (v : Addr d k) : Prop where
  lo : a ≤ k
  hi : k ≤ b
  stop : k = b ∨ Deep v 1
  born : k = a ∨ ¬ Deep v 2

/-- Actual finite labels for the partition, containing no dummy levels. -/
abbrev Label (d a b : ℕ) :=
  Σ k : Fin (b+1), {v : Addr d k.val // Leaf a b v}

def tile (q : Label d a b) := box q.2.val

theorem labels_finite (d a b : ℕ) : Finite (Label d a b) := by
  unfold Label Addr
  infer_instance

theorem parent_child {v : Addr d k} {x : Point d} (hx : x ∈ box v) :
    ∃ w : Addr d (k+1), x ∈ box w ∧
      ∀ i, 2 * (v i).val ≤ (w i).val ∧ (w i).val ≤ 2 * (v i).val + 1 := by
  have h (i : Fin d) :
      ∃ t : Fin (2^(k+1)), ((t : ℝ) ≤ scale (k+1)*x i ∧
        scale (k+1)*x i ≤ (t : ℝ)+1) ∧
        2 * (v i).val ≤ t.val ∧ t.val ≤ 2 * (v i).val + 1 := by
    have hv := (v i).isLt
    have hu : 2^(k+1) = 2^k * 2 := pow_succ _ _
    by_cases hmid : scale (k+1)*x i ≤ 2*(v i : ℝ)+1
    · refine ⟨⟨2*(v i).val,by omega⟩,?_,by dsimp <;> omega⟩
      simp only [Fin.val_mk, Nat.cast_mul, Nat.cast_ofNat]
      rw [scale_succ] at hmid ⊢
      constructor <;> linarith only [hmid,(hx i).1]
    · refine ⟨⟨2*(v i).val+1,by omega⟩,?_,by dsimp <;> omega⟩
      simp only [Fin.val_mk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [scale_succ] at hmid ⊢
      constructor <;> linarith only [hmid,(hx i).2]
  choose w hw using h
  exact ⟨w,fun i => (hw i).1,fun i => (hw i).2⟩

theorem leaf_after {x : Point d} (n : ℕ) {v : Addr d k} (hx : x ∈ box v)
    (ha : a ≤ k) (hb : k+n = b) (hv : k = a ∨ ¬ Deep v 2) :
    ∃ q : Label d a b, x ∈ tile q := by
  induction n generalizing k with
  | zero =>
    refine ⟨⟨⟨k,by omega⟩,⟨v,⟨ha,by omega,Or.inl (by omega),hv⟩⟩⟩,hx⟩
  | succ n ih =>
    by_cases hd : Deep v 1
    · exact ⟨⟨⟨k,by omega⟩,⟨v,⟨ha,by omega,Or.inr hd,hv⟩⟩⟩,hx⟩
    obtain ⟨w,hw,hrel⟩ := parent_child hx
    refine ih (k := k+1) (v := w) hw (by omega) (by omega) (Or.inr ?_)
    intro hdeep
    apply hd
    intro i
    have hn : 2^(k+1) = 2^k * 2 := pow_succ _ _
    have hm := hdeep i
    have ht := hrel i
    omega

theorem cover (hab : a ≤ b) :
    (⋃ q : Label d a b, tile q) = unitCube d := by
  refine Subset.antisymm (iUnion_subset fun q => box_subset q.2.val) ?_
  intro x hx
  obtain ⟨v,hv⟩ := box_cover a hx
  exact mem_iUnion.mpr (leaf_after (b-a) hv le_rfl (Nat.add_sub_of_le hab) (Or.inl rfl))

variable {v : Addr d k} {w : Addr d l} {x : Point d}

theorem Leaf.stop_before (hv : Leaf a b v) (h : k < b) : Deep v 1 :=
  hv.stop.resolve_left h.ne

theorem Leaf.outer_after (hv : Leaf a b v) (h : a < k) : ¬ Deep v 2 :=
  hv.born.resolve_left h.ne'

/-- Even a corner contact forces the levels to be consecutive or equal. -/
theorem balance_le (hv : Leaf a b v) (hw : Leaf a b w) (hx : x ∈ box v) (hy : x ∈ box w) :
    l ≤ k+1 := by
  by_contra! hl
  have hd := hv.stop_before (by have := hw.hi; omega)
  have hc : StrictClear (k+1+1) 2 x := ((hd.clear hx).doubled.doubled).weaken (by norm_num)
  apply hw.outer_after (by have := hv.lo; omega)
  exact StrictClear.deep (m := 2) (by simpa using hc.finer (show k+1+1 ≤ l by omega)) hy

theorem balanced (hv : Leaf a b v) (hw : Leaf a b w) (h : (box v ∩ box w).Nonempty) :
    (l ≤ k+1 ∧ k ≤ l+1) ∧
      (dyadic k ≤ 2*dyadic l ∧ dyadic l ≤ 2*dyadic k) := by
  obtain ⟨x,hx,hy⟩ := h
  have h₁ := balance_le hv hw hx hy
  have h₂ := balance_le hw hv hy hx
  have hdouble (n : ℕ) : 2*dyadic (n+1) = dyadic n := by
    simp only [dyadic, pow_succ]
    ring
  refine ⟨⟨h₁,h₂⟩,?_,?_⟩
  · rw [← hdouble k]
    exact mul_le_mul_of_nonneg_left (dyadic_le_of_le h₁) (by norm_num)
  · rw [← hdouble l]
    exact mul_le_mul_of_nonneg_left (dyadic_le_of_le h₂) (by norm_num)

theorem inner_level_le (hv : Leaf a b v) (hw : Leaf a b w) (hx : x ∈ inner v)
    (hy : x ∈ box w) : l ≤ k := by
  by_contra! hl
  have hd := hv.stop_before (hl.trans_le hw.hi)
  have hc : StrictClear (k+1) 2 x := by simpa using (hd.strict hx).doubled
  apply hw.outer_after (hv.lo.trans_lt hl)
  exact StrictClear.deep (m := 2) (by simpa using hc.finer hl) hy

theorem same_level_unique {u : Addr d k} (hx : x ∈ inner v) (hy : x ∈ box u) : v = u := by
  funext i
  have hv : (v i : ℝ) < (u i : ℝ)+1 := (hx i).1.trans_le (hy i).2
  have hu : (u i : ℝ) < (v i : ℝ)+1 := (hy i).1.trans_lt (hx i).2
  have hv' : (v i).val < (u i).val+1 := by exact_mod_cast hv
  have hu' : (u i).val < (v i).val+1 := by exact_mod_cast hu
  apply Fin.ext
  omega

theorem unique (p q : Label d a b) (hx : x ∈ inner p.2.val) (hy : x ∈ inner q.2.val) :
    p = q := by
  rcases p with ⟨k,v,hv⟩
  rcases q with ⟨l,w,hw⟩
  have h₁ := inner_level_le hv hw hx (inner_subset _ hy)
  have h₂ := inner_level_le hw hv hy (inner_subset _ hx)
  have hkl : k = l := Fin.ext (le_antisymm h₂ h₁)
  subst l
  have he : v = w := same_level_unique hx (inner_subset _ hy)
  subst w
  rfl

def Wall (x : Point d) : Prop := ∃ i, x i = 0 ∨ x i = 1

theorem wall_shallow (hx : x ∈ box v) (hw : Wall x) : ¬ Deep v 1 := by
  intro hd
  obtain ⟨i,hi⟩ := hw
  have hc := hd.clear hx i
  rcases hi with hi | hi <;> rw [hi] at hc <;> norm_num at hc <;> linarith

theorem on_wall (hv : Leaf a b v) (hx : x ∈ box v) (hw : Wall x) : k = b :=
  hv.stop.resolve_right (wall_shallow hx hw)

theorem terminal_at_wall {u : Addr d b} (hab : a ≤ b) (hx : x ∈ box u) (hw : Wall x) :
    Leaf a b u :=
  ⟨hab,le_rfl,Or.inl rfl,Or.inr fun h => wall_shallow hx hw (h.mono (by decide))⟩

end RitzPk.Completion.Geometry.Transition
