import RitzPk.FitV8Edge
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge
open Polynomial Set Filter
open scoped Topology BigOperators
variable {q : ℕ} {a h x : ℝ}

def sq (u y z v w r : ℝ) := (u-v)^2+(y-w)^2+(z-r)^2

theorem minus (m : ℕ) {u y z v t : ℝ} (hu : u ∈ Icc (0:ℝ) (1/2))
    (hv : v ∈ Icc (0:ℝ) (1/2)) (hy : 0 < y-u^m) (ht : t ≤ 0) :
    (y-u^m)^2 ≤ 2 * sq u y z v (v^m+t) |t| := by
  have hp : y-u^m ≤ |u-v| + |y-(v^m+t)| := by
    linarith [le_abs_self (y-(v^m+t)),neg_le_abs (u^m-v^m),power_lip m hu hv]
  have h := pow_le_pow_left₀ hy.le hp 2
  unfold sq
  nlinarith [sq_nonneg (|u-v|-|y-(v^m+t)|),sq_abs (u-v),sq_abs (y-(v^m+t)),sq_nonneg (z-|t|)]

def cost (q : ℕ) (a h : ℝ) (Y Z : ℝ × ℝ) :=
  sq Y.1 ((poly q a h).eval Y.1+Y.2) |Y.2| Z.1 (Z.1^(q+1)+Z.2) |Z.2|

def region (q : ℕ) (a h : ℝ) (Z : ℝ × ℝ) :=
  {Y : ℝ × ℝ | Y.1 ∈ Ioo a (node a h q) ∧ Y.2 < 0 ∧
    0 < (poly q a h).eval Y.1 + Y.2 - Y.1^(q+1) ∧
    2 * cost q a h Y Z < ((poly q a h).eval Y.1 + Y.2 - Y.1^(q+1))^2}

theorem open_region (q : ℕ) (a h : ℝ) (Z : ℝ × ℝ) : IsOpen (region q a h Z) := by
  have hp : Continuous (fun Y : ℝ × ℝ => (poly q a h).eval Y.1) :=
    (poly q a h).continuous.comp continuous_fst
  unfold region
  simp only [Set.setOf_and]
  exact (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt continuous_const (by fun_prop)).inter
        (isOpen_lt (by unfold cost sq; fun_prop) (by fun_prop))))

theorem gap (hq : 1 ≤ q) (ha : 0 ≤ a) (hh : 0 < h) (hb : node a h q ≤ 1/2) :
    ∃ Z : ℝ × ℝ, Z.1 ∈ Ioo a (node a h q) ∧ 0 < Z.2 ∧
      (region q a h Z).Nonempty ∧ IsOpen (region q a h Z) ∧
      ∀ Y ∈ region q a h Z, ∀ W : ℝ × ℝ, W.1 ∈ Icc (0:ℝ) (1/2) →
        cost q a h Y W ≤ cost q a h Y Z → 0 < W.2 := by
  obtain ⟨x,hx,hf⟩ := overshoot hq a hh
  let e := (poly q a h).eval x - x^(q+1)
  have he : 0 < e := sub_pos.mpr hf
  let Z := (x,e/2)
  refine ⟨Z,hx,half_pos he,⟨(x,-(e/4)),?_⟩,open_region _ _ _ _,?_⟩
  · change x ∈ _ ∧ -(e/4) < 0 ∧ 0 < (poly q a h).eval x + -(e/4) - x^(q+1) ∧ _
    refine ⟨hx,by linarith,by unfold e; linarith,?_⟩
    dsimp only [cost,sq,Z]
    rw [abs_of_neg (show -(e/4) < 0 by linarith),abs_of_pos (half_pos he),
      show (poly q a h).eval x = e + x^(q+1) by unfold e; ring]
    nlinarith [sq_pos_of_pos he]
  · rintro Y ⟨hy,_,hp,hg⟩ W hw hw'
    by_contra! hn
    have hy' : Y.1 ∈ Icc (0:ℝ) (1/2) := ⟨ha.trans hy.1.le,hy.2.le.trans hb⟩
    exact (not_lt_of_ge (minus _ hy' hw hp hn (z := |Y.2|)))
      ((mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ) ≤ 2)).trans_lt hg)

end RitzPk.FitV8.Edge
