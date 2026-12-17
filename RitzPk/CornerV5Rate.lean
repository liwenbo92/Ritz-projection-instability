import RitzPk.CornerV5Diagonal
noncomputable section
set_option autoImplicit false
namespace RitzPk.CornerV5
open Filter Finset
open scoped Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open RitzMain.Analysis.ScaleSelection

theorem gain_rate {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    {H h e : ℕ → ℝ} (hh : ∀ i, 0 < H i)
    (hl : ∀ i : ℕ, 1 ≤ i → 1+|Real.log (h i)| ≤ D*(1+(i:ℝ)))
    (he : ∀ i : ℕ, 1 ≤ i → c*H i^2*(3/2:ℝ)^i ≤ e i)
    (j : ℕ) : Tendsto (fun i => e i/(H i^2*(1+|Real.log (h i)|)^j)) atTop atTop := by
  have ht := same_sequence_polylog (γ:=3/2) (by norm_num) hc hD
    (hMin:=h) (inputNorm:=fun _ => 1) (outputNorm:=fun i => e i/H i^2)
    (fun _ _ => rfl) hl (fun i hi => by
      rw [le_div_iff₀ (pow_pos (hh i) _),mul_right_comm]
      exact he i hi) j (by positivity)
  simpa only [Real.rpow_natCast,mul_one,div_div] using ht.1

end RitzPk.CornerV5
