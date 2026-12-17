import RitzPk.LocalWeight

/-!
# Coercivity of the regularized multiplier

In the planar estimate take b = A⁻¹. In higher dimensions take b = 0 and A = 1.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.LocalEnergy
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric InnerProductSpace
open scoped ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem divergence_eq {R : ℝ} (hR : 0 < R) (b r : ℝ) :
    divergence d R b r * (R^2+r^2)^2 =
      (d:ℝ)*numer R b (R^2+r^2)*R^2 +
      (((d:ℝ)-2)*numer R b (R^2+r^2)+2*b)*r^2 := by
  have h : 0 < R^2 + r^2 := by positivity
  unfold divergence factor
  dsimp only
  field_simp
  ring

theorem divergence_bounds (hd : 2 ≤ d) {R b r A : ℝ} (hR : 0 < R)
    (hA : 1 ≤ A) (hb : A⁻¹ ≤ (d:ℝ)-2+2*b)
    (hn : 1 ≤ numer R b (R^2+r^2)) :
    1 ≤ divergence d R b r * A * (R^2+r^2) ∧
    (r^2 ≤ R^2 → 1 ≤ 2*R^2*divergence d R b r) := by
  have ha : 0 < A := by linarith
  have ht : 0 < R^2 + r^2 := by positivity
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hm : 2 ≤ (d:ℝ) * numer R b (R^2+r^2) := by nlinarith
  have hl : A⁻¹ ≤ ((d:ℝ)-2)*numer R b (R^2+r^2)+2*b := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr hn)]
  have he : 2*R^2 + A⁻¹*r^2 ≤ divergence d R b r * (R^2+r^2)^2 := by
    rw [divergence_eq hR]
    exact add_le_add (mul_le_mul_of_nonneg_right hm (sq_nonneg R))
      (mul_le_mul_of_nonneg_right hl (sq_nonneg r))
  constructor
  · apply le_of_mul_le_mul_right _ ht
    calc
      1 * (R^2+r^2) ≤ (2*R^2+A⁻¹*r^2) * A := by
        rw [add_mul,mul_right_comm A⁻¹,inv_mul_cancel₀ ha.ne']
        nlinarith [mul_le_mul_of_nonneg_right hA (sq_nonneg R)]
      _ ≤ _ := by
        convert! mul_le_mul_of_nonneg_right he ha.le using 1
        ring
  · intro hr
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    have hle : (R^2 + r^2)^2 ≤ (2 * R^2)^2 := by
      exact pow_le_pow_left₀ ht.le (by linarith) _
    have hlow : 2*R^2 ≤ divergence d R b r * (R^2+r^2)^2 :=
      le_trans (le_add_of_nonneg_right (by positivity)) he
    nlinarith only [hle,mul_le_mul_of_nonneg_left hlow (show 0 ≤ 2 * R^2 by positivity)]

theorem cross_bound {u D g t r z n A : ℝ} (hA : 0 < A) (ht : 0 < t)
    (hr : 0 ≤ r) (htr : r^2 ≤ t) (hD : 1 ≤ D * A * t)
    (hg : 0 ≤ g) (hz : |z| ≤ g*r) (hn : 1 ≤ n) (hn' : n ≤ 2) :
    0 ≤ u^2*D/2 + 2*u*z*(n/t) + 8*A*g^2 := by
  have hl : -(4 * |u| * g*r) ≤ 2*u*z*n := by
    refine neg_le.mp ?_
    apply le_trans (neg_le_abs _)
    rw [abs_mul, abs_mul, abs_mul,abs_of_nonneg (show 0 ≤ n by linarith),
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    calc
      2 * |u| * |z| * n ≤ 2 * |u| * (g*r)*2 := by gcongr
      _ = _ := by ring
  have he : 0 ≤ u^2 - 8*A * |u| * g*r + 16*A^2*g^2*t := by
    have he' := sq_nonneg (|u|-4*A*g*r)
    nlinarith only [he',sq_abs u, mul_le_mul_of_nonneg_left htr
      (show 0 ≤ 16 * A^2 * g^2 by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < 2*A*t by positivity)
  rw [zero_mul]
  field_simp
  nlinarith only [he,mul_le_mul_of_nonneg_left hD (sq_nonneg u),
    mul_le_mul_of_nonneg_left hl hA.le]

end RitzPk.LocalEnergy
