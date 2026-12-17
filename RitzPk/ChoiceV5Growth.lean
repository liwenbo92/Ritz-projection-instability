import RitzPk.ChoiceV5Mesh
import RitzPk.FixedV5Series
import RitzPk.MappedSequence
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace RitzPk.AffineInterior.Selection
open Finset Filter
open scoped Classical Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Completion Completion.Inputs
open scoped ENNReal Distributions
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ}

theorem exponential {c g : ℝ} (hc : 0 < c) {y : ℕ → ℝ}
    (hy : ∀ j, 1 ≤ j → c*g^j ≤ 2*(width j : ℝ)^2*y j)
    {b : ℝ} (hb : 1 < b) (hbg : b < g) : ∀ᶠ j in atTop, b^j ≤ y j := by
  have hb' := zero_lt_one.trans hb
  have ht := tendsto_gain_div_index_rpow ((one_lt_div hb').mpr hbg) 4
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually (eventually_ge_atTop (72/c))] with j hj h
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hj0 := zero_lt_one.trans_le hj'
  change 72/c ≤ (g/b)^j/(j:ℝ)^(4:ℝ) at h
  rw [show (4:ℝ) = (↑(4:ℕ):ℝ) by norm_num,Real.rpow_natCast,div_pow] at h

  have hw : (width j : ℝ) ≤ 6*(j:ℝ)^2 := by
    simp only [width,Nat.cast_mul,Nat.cast_succ]
    nlinarith
  have hpos := pos j
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(width j : ℝ)^2)
  apply le_trans _ (hy j hj)
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hw 2)
    (pow_pos hb' j).le
  have h2 : 72 * (b^j * (j:ℝ)^4) ≤ g^j*c := by
    field_simp at h
    linarith only [h]
  linarith only [h1,h2]

theorem powers {B b : ℝ} (hB : 0 < B) (hb : 1 < b) {y h : ℕ → ℝ}
    (hy : ∀ᶠ j in atTop, b^j ≤ y j)
    (hl : ∀ j : ℕ, 1 ≤ j → logScale ell (h j) ≤ B * (1+(j:ℝ))) (p : ℝ) :
    Tendsto (fun j => y j / (logScale ell (h j))^p) atTop atTop := by
  have ht := (same_sequence_polylog hb one_pos hB (hMin:=fun j => h j/ell)
    (inputNorm:=fun _ => 1) (outputNorm:=fun j => b^j) (fun _ _ => rfl)
    hl (fun _ _ => by simp) (max p 0) (le_max_right _ _)).1
  apply tendsto_atTop_mono' atTop _ ht
  filter_upwards [hy] with j hj
  rw [mul_one]
  have h1 := logScale_ge_one ell (h j)
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) p
  exact (div_le_div_of_nonneg_right hj (Real.rpow_nonneg
    (zero_le_one.trans h1) (max p 0))).trans (div_le_div_of_nonneg_left
    ((pow_pos (zero_lt_one.trans hb) j).le.trans hj) hp
    (Real.rpow_le_rpow_of_exponent_le h1 (le_max_left p 0)))

end RitzPk.AffineInterior.Selection
