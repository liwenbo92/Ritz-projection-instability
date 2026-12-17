import RitzPk.FitV8Vector
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge
open Polynomial Set Filter
open scoped Topology BigOperators RealInnerProductSpace
variable {q : ℕ} {a h x : ℝ}

theorem nearest_strip (hq : 1 ≤ q) (ha : 0 ≤ a) (hh : 0 < h) (hb : node a h q ≤ 1/2) :
    ∃ U : Set (ℝ × ℝ), U.Nonempty ∧ IsOpen U ∧ ∀ Y ∈ U,
      Y.1 ∈ Ioo a (node a h q) ∧ Y.2 ∈ Ioo (-(q*h)) 0 ∧
      let S := Icc (0:ℝ) (1/2) ×ˢ Icc (-1:ℝ) 1
      (∃ W ∈ S, IsMinOn (cost q a h Y) S W) ∧
      ∀ W ∈ S, IsMinOn (cost q a h Y) S W → 0 < W.2 := by
  obtain ⟨x,hx,he⟩ := overshoot hq a hh
  let e := (poly q a h).eval x - x^(q+1)
  have hp : 0 < e := sub_pos.mpr he
  have hsmall : (q:ℝ)*h ≤ 1 := by unfold node at hb; linarith
  have he' : e ≤ 1 := (le_abs_self _).trans ((rates hh ⟨hx.1.le,hx.2.le⟩).1.trans
    (pow_le_one₀ (by positivity) hsmall))
  let Z := (x,e/2)
  have hm : (region q a h Z).Nonempty := by
    refine ⟨(x,-(e/4)),hx,show -(e/4) < 0 by linarith,?_,?_⟩
    · change 0 < (poly q a h).eval x + -(e/4) - x^(q+1)
      unfold e
      linarith
    · dsimp only [cost,sq,Z]
      rw [abs_of_neg (show -(e/4) < 0 by linarith),abs_of_pos (half_pos hp),
        show (poly q a h).eval x = e + x^(q+1) by unfold e; ring]
      nlinarith [sq_pos_of_pos hp]
  refine ⟨_,hm,open_region _ _ _ _,?_⟩
  rintro Y ⟨hy,ht,hu,hg⟩
  have hq' : 0 ≤ (q:ℝ)*h := by positivity
  have hv := (le_abs_self _).trans ((rates hh ⟨hy.1.le,hy.2.le⟩).1.trans
    (pow_le_of_le_one hq' hsmall (Nat.succ_ne_zero q)))
  refine ⟨hy,⟨by linarith,ht⟩,?_⟩
  intro S
  have hz : Z ∈ S := ⟨⟨ha.trans hx.1.le,hx.2.le.trans hb⟩,
    show e/2 ∈ Icc (-1:ℝ) 1 from ⟨by linarith,by linarith⟩⟩
  refine ⟨(isCompact_Icc.prod isCompact_Icc).exists_isMinOn ⟨Z,hz⟩
    (by unfold cost sq; fun_prop),?_⟩
  intro W hw hw'
  by_contra! hn
  have hy' : Y.1 ∈ Icc (0:ℝ) (1/2) := ⟨ha.trans hy.1.le,hy.2.le.trans hb⟩
  exact (not_lt_of_ge (minus _ hy' hw.1 hu hn (z := |Y.2|)))
    ((mul_le_mul_of_nonneg_left (hw' hz) (by norm_num : (0:ℝ) ≤ 2)).trans_lt hg)

def exactMap (q : ℕ) := patch (fun x => x^(q+1))
def stripMap (q : ℕ) (a h : ℝ) := patch (fun x => (poly q a h).eval x)
def surface (q : ℕ) := exactMap q '' (Icc (0:ℝ) (1/2) ×ˢ Icc (-1:ℝ) 1)

theorem matched (hh : 0 < h) (Y : ℝ × ℝ) (hx : Y.1 ∈ Icc a (node a h q)) (b : Bool) :
    dist (stripMap q a h Y) (exactMap q Y) ≤ (q*h)^(q+1) ∧
    dist (unitN (deriv (fun x => (poly q a h).eval x) Y.1) b)
      (unitN (deriv (fun x => x^(q+1)) Y.1) b) ≤ 2 * ((q+1:ℝ)*(q*h)^q) := by
  obtain ⟨he,hd⟩ := rates hh hx
  refine ⟨le_trans ?_ he,(unit_bound _ _ b).trans (mul_le_mul_of_nonneg_left hd (by norm_num))⟩
  apply le_of_sq_le_sq _ (abs_nonneg _)
  unfold stripMap exactMap patch
  rw [vec_sq,sq_abs]
  unfold sq
  exact le_of_eq (by ring)

theorem to_surface (Y W : ℝ × ℝ) :
    IsMinOn (cost q a h Y) (Icc (0:ℝ) (1/2) ×ˢ Icc (-1:ℝ) 1) W ↔
      IsMinOn (dist (stripMap q a h Y)) (surface q) (exactMap q W) := by
  have he (V : ℝ × ℝ) : dist (stripMap q a h Y) (exactMap q V)^2 = cost q a h Y V :=
    vec_sq _ _ _ _ _ _
  constructor
  · intro hm X hX
    obtain ⟨V,hV,rfl⟩ := hX
    exact le_of_sq_le_sq (by rw [he,he]; exact hm hV) dist_nonneg
  · intro hm V hV
    change cost q a h Y W ≤ cost q a h Y V
    rw [← he,← he]
    exact pow_le_pow_left₀ dist_nonneg (hm ⟨V,hV,rfl⟩) 2

end RitzPk.FitV8.Edge
