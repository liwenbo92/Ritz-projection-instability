import RitzPk.FitV8Gap
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge
open Polynomial Set Filter
open scoped Topology BigOperators
variable {q : ℕ} {a h x : ℝ}

theorem rates (hh : 0 < h) (hx : x ∈ Icc a (node a h q)) :
    |(poly q a h).eval x - x^(q+1)| ≤ (q*h)^(q+1) ∧
    |deriv (fun t => (poly q a h).eval t) x - deriv (fun t => t^(q+1)) x| ≤
      (q+1:ℝ)*(q*h)^q := by
  let S := Finset.range (q+1)
  let f := fun (i : ℕ) (t : ℝ) => t - node a h i
  let D := fun t => ∏ i ∈ S, f i t
  have hb (T : Finset ℕ) (ht : T ⊆ S) :
      |∏ i ∈ T, f i x| ≤ (q*h)^T.card := by
    rw [Finset.abs_prod,← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
    intro i hi
    have hi' : (i:ℝ) ≤ q := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp (ht hi))
    have hu := hx.2
    unfold node at hu
    unfold f node
    rw [abs_le]
    constructor <;> nlinarith [hx.1,Nat.cast_nonneg (α := ℝ) i]
  constructor
  · rw [formula,sub_right_comm,sub_self,zero_sub,abs_neg]
    simpa only [S,Finset.card_range,f] using hb S (Subset.rfl)
  · have hf : HasDerivAt D (∑ i ∈ S, (∏ j ∈ S.erase i, f j x) • (1:ℝ)) x :=
      HasDerivAt.fun_finsetProd (f := f) (f' := fun _ => 1) (fun i _ =>
        (hasDerivAt_id' x).sub_const _)
    have he : (fun t => (poly q a h).eval t) = (fun t => t^(q+1)) - D :=
      funext (formula q a h)
    rw [he,((hasDerivAt_pow (q+1) x).sub hf).deriv,(hasDerivAt_pow _ x).deriv,
      sub_right_comm,sub_self,zero_sub,abs_neg]
    simp only [smul_eq_mul,mul_one]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ S, (q*h)^q := by
        apply Finset.sum_le_sum
        intro i hi
        have ht := hb _ (Finset.erase_subset i S)
        rwa [Finset.card_erase_of_mem hi,show S.card = q+1 from Finset.card_range _,
          Nat.add_sub_cancel] at ht
      _ = _ := by simp [S]

theorem nearest (hq : 1 ≤ q) (ha : 0 ≤ a) (hh : 0 < h) (hb : node a h q ≤ 1/2) :
    ∃ U : Set (ℝ × ℝ), U.Nonempty ∧ IsOpen U ∧ ∀ Y ∈ U,
      Y.1 ∈ Ioo a (node a h q) ∧ Y.2 < 0 ∧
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
  refine ⟨hy,ht,?_⟩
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

end RitzPk.FitV8.Edge
