import RitzPk.V05Finite
import RitzPk.CornerV5Ritz
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Completion
open scoped Classical ENNReal Distributions
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  (hd : 2 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d))) (M : BoundaryFittedMesh Ω)
local notation "F" => simplicialFullPk Ω 1 M.complex

open Completion.Inputs

theorem factor_small (hd3 : 3 ≤ d) : 4*(1/16:ℝ)^(d-2) < 1 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/16) (by norm_num)
    (show 1 ≤ d-2 by omega)
  norm_num at h
  linarith

theorem scaled_ritz_lower (hd3 : 3 ≤ d) (f : TestFunction Ω ℝ ⊤)
    (X : ℕ → E d) (n : ℕ) (φ : F) {α B s b : ℝ}
    (ha : α ≠ 0) (hb : 0 < B) (hs : 0 < s) (hb' : 0 < b)
    (hsize : M.maxDiameter ≤ b*s) (hpos : 0 ≤ M.maxDiameter)
    (hφ : H01_dirichlet Ω φ.val φ.val ≤ B*s^(d-2)) (hroot : rep hΩ M φ (X 0) = 1)
    (hf : f (X n) = 0)
    (hload : ∀ w : F, H01_dirichlet Ω (H01_test Ω f) w.val = α*s^d * rep hΩ M w (X 0))
    {q : Form} {z p C : ℝ} (hz : 0 ≤ z)
    (hp : 0 < p) (hl : ∀ x y, p*(2*x+y)^2 ≤ q.Q x y) (ht : q.Q 1 (-2) ≤ C)
    (hsmall : 4*max z (C/(1-4*(1/16:ℝ)^(d-2))) ≤ p)
    (hreplace : ∀ (v : F) (a : ℕ → ℝ), a 0 = rep hΩ M v (X 0) →
      ∃ w : F, rep hΩ M w (X 0) = a 0 ∧
        H01_dirichlet Ω w.val w.val - H01_dirichlet Ω v.val v.val =
          s^(d-2)*(q.chain ((1/16:ℝ)^(d-2)) z n a -
            q.chain ((1/16:ℝ)^(d-2)) z n (fun i => rep hΩ M v (X i)))) :
    |α|/(B*b^2) * M.maxDiameter^2 * (3/2:ℝ)^n ≤
      error hd hΩ M (BaireInput.ofTest f) := by
  have h := ritz_lower hd hΩ M f X n φ (mul_ne_zero ha (pow_ne_zero d hs.ne'))
    (mul_pos hb (pow_pos hs _)) hφ hroot hf hload (by positivity) (factor_small hd3)
    hz hp hl ht hsmall (pow_pos hs _) hreplace
  have ht' := ENNReal.toReal_mono (error_finite hd hΩ M (BaireInput.ofTest f)) h
  rw [ENNReal.toReal_ofReal (by positivity)] at ht'
  apply le_trans _ ht'
  calc
    _ ≤ |α|/(B*b^2) * (b*s)^2 * (3/2:ℝ)^n := by gcongr
    _ = _ := by
      rw [abs_mul,abs_of_pos (pow_pos hs _),
        show s^d = s^(d-2)*s^2 by rw [← pow_add,Nat.sub_add_cancel hd]]
      field_simp

end RitzPk.CornerV5
