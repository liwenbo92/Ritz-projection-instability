import RitzPk.FitV8Good
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge
open Polynomial Set Filter
open scoped Topology BigOperators RealInnerProductSpace
variable {q : ℕ} {a h x : ℝ}

abbrev Space := EuclideanSpace ℝ (Fin 3)
def vec (x y z : ℝ) : Space := WithLp.toLp 2 ![x,y,z]
def patch (f : ℝ → ℝ) (p : ℝ × ℝ) := vec p.1 (f p.1 + p.2) |p.2|
def raw (u : ℝ) (b : Bool) := vec (if b then -u else u) (if b then 1 else -1) (-1)
def unitN (u : ℝ) (b : Bool) := (Real.sqrt (u^2+2))⁻¹ • raw u b

theorem vec_sq (u y z v w r : ℝ) :
    dist (vec u y z) (vec v w r) ^ 2 = sq u y z v w r := by
  simp [EuclideanSpace.dist_sq_eq,Fin.sum_univ_succ,vec,Real.dist_eq,sq_abs,sq,add_assoc]

theorem raw_norm (u : ℝ) (b : Bool) : ‖raw u b‖ = Real.sqrt (u^2+2) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (by positivity),EuclideanSpace.real_norm_sq_eq]
  cases b <;> simp [raw,vec,Fin.sum_univ_succ] <;> ring

theorem unit_properties (u : ℝ) (b : Bool) :
    ‖unitN u b‖ = 1 ∧ unitN u b 1 = normalY u b ∧ unitN u b 2 < 0 ∧
    ⟪unitN u b, vec 1 u 0⟫ = 0 ∧ ⟪unitN u b, vec 0 1 (if b then 1 else -1)⟫ = 0 := by
  have hp : 0 < Real.sqrt (u^2+2) := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [unitN,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),raw_norm,inv_mul_cancel₀ hp.ne']
  · simp [unitN,raw,vec,normalY,div_eq_inv_mul]
  · simp [unitN,raw,vec,hp]
  · cases b <;> simp [unitN,raw,vec,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ] <;> ring
  · cases b <;> simp [unitN,raw,vec,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]

theorem unit_bound (u v : ℝ) (b : Bool) : dist (unitN u b) (unitN v b) ≤ 2 * |u-v| := by
  have hd : dist (raw u b) (raw v b) = |u-v| := by
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    rw [raw,raw,vec_sq,sq_abs]
    cases b <;> simp [sq]
    ring
  have hn (w : ℝ) : 1 ≤ ‖raw w b‖ := by
    rw [raw_norm]
    nlinarith [Real.sqrt_nonneg (w^2+2),Real.sq_sqrt (show 0 ≤ w^2+2 by positivity)]
  have he (w : ℝ) : ‖raw w b‖ • unitN w b = raw w b := by
    have hp := (zero_lt_one.trans_le (hn w)).ne'
    unfold unitN
    rw [← raw_norm w b,smul_smul,mul_inv_cancel₀ hp,one_smul]
  have ht := dist_triangle (‖raw u b‖ • unitN u b) (‖raw v b‖ • unitN v b)
    (‖raw u b‖ • unitN v b)
  rw [dist_smul₀,Real.norm_eq_abs,abs_norm,dist_eq_norm_sub (‖raw v b‖ • unitN v b),← sub_smul,
    norm_smul,(unit_properties v b).1,mul_one] at ht
  have hl := abs_norm_sub_norm_le (raw v b) (raw u b)
  rw [← dist_eq_norm_sub,dist_comm,hd] at hl
  rw [Real.norm_eq_abs,he,he,hd] at ht
  exact (le_mul_of_one_le_left dist_nonneg (hn u)).trans (ht.trans (by linarith))

end RitzPk.FitV8.Edge
