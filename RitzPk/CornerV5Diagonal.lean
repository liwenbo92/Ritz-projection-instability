import RitzPk.CornerV5Tail
noncomputable section
set_option autoImplicit false
namespace RitzPk.CornerV5
open Filter Finset
open scoped Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem diagonal [CompleteSpace X] (T : ℕ → X →L[ℝ] Y) (x : ℕ → X) (H L : ℕ → ℝ)
    (hx : Tendsto x atTop (𝓝 0)) (hh : ∀ n, 0 < H n) (hl : ∀ n, 1 ≤ L n)
    (hg : ∀ j : ℕ, Tendsto (fun n => ‖T n (x n)‖ / (H n ^ 2 * L n ^ j)) atTop atTop) :
    ∃ (n : ℕ → ℕ) (a : ℕ → ℝ), StrictMono n ∧
      (∀ j, a j = weight j ∨ a j = 2*weight j) ∧
      Summable (fun i => a i • x (n i)) ∧
      ∀ p : ℝ, Tendsto (fun j => ‖T (n j) (∑' i, a i • x (n i))‖ /
        (H (n j)^2 * L (n j)^p)) atTop atTop := by
  let B := fun (j n : ℕ) => 2*((j:ℝ)+1)*(H n^2 * L n^j)
  have hL (i) := zero_lt_one.trans_le (hl i)
  have hb (j n) : 0 < B j n := by have := hh n;have hln := hL n;unfold B;positivity
  have h (j : ℕ) : ∀ᶠ n in atTop, 2*B j n ≤ weight j * ‖T n (x n)‖ := by
    have hw : 0 < weight j := by unfold weight;positivity
    filter_upwards [(hg j).eventually (eventually_ge_atTop (4*((j:ℝ)+1)/weight j))] with n hn
    have := hh n
    have hln := hL n
    rw [div_le_div_iff₀ hw (by positivity)] at hn
    unfold B
    linarith
  obtain ⟨n,a,hn,ha,hs,he⟩ := fixed_tail T x B hx hb h
  refine ⟨n,a,hn,ha,hs,fun p => ?_⟩
  apply tendsto_atTop_mono' _ _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop p)] with j hj
  have := hh (n j)
  have hln := hL (n j)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (he j)
  have hp := Real.rpow_le_rpow_of_exponent_le (hl (n j)) hj
  rw [Real.rpow_natCast] at hp
  unfold B
  refine le_trans (b:=((j:ℝ)+1)*(H (n j)^2 * L (n j)^j)) ?_ (by linarith)
  gcongr
  linarith

end RitzPk.CornerV5
