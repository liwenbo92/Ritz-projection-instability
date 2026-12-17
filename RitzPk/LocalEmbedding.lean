import RitzPk.LocalControl

/-!
# Bounds in the essential supremum norm on the actual trial space
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.LocalEnergy
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric InnerProductSpace
open scoped ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open RitzPk.Completion RitzPk.Completion.Geometry.FixedChart
variable {k : ℕ} {M : MappedMesh Ω} {c : ℝ}

def cost (Ω : TopologicalSpace.Opens (E d)) (ell c : ℝ) : ℝ :=
  Real.sqrt (32*c*logCost (diam (closure (Ω : Set (E d)))) ell)

theorem cost_pos (Ω : TopologicalSpace.Opens (E d)) (ell : ℝ) (hc : 0 < c) :
    0 < cost Ω ell c := by
  have h : 0 < logCost (diam (closure (Ω : Set (E d)))) ell :=
    zero_lt_two.trans_le (logCost_ge _ _)
  unfold cost
  positivity

theorem LocalBound.planar {Ω : TopologicalSpace.Opens (E 2)} {M : MappedMesh Ω}
    (h : LocalBound M k c) (hc : 0 < c) {ell : ℝ} (hl : 0 < ell)
    (v : H01 Ω) (hv : v ∈ (M.pkStage k).V) :
    physicalEssentialSup Ω v ≠ ⊤ ∧ (physicalEssentialSup Ω v).toReal ≤
      cost Ω ell c * Real.sqrt (logScale ell M.minDiameter) * ‖H01_gradient Ω v‖ := by
  have hL := zero_lt_one.trans_le (logScale_ge_one ell M.minDiameter)
  have hc' := cost_pos Ω ell hc
  apply on_cells M v (by positivity)
  intro i
  obtain ⟨a,ha,hS⟩ := cell_ball M i
  have hB := M.bounded.closure
  have hm := (diameters_pos (by decide) M).1
  have ht := (cell_diameter_bounds M i).1
  have hr := hm.trans_le ht
  have w := log_weight (Ω := Ω) (a := a) (by decide) hl hm ht
    (diam_mono (cell_in_closure M i) hB)
    (fun x hx => by rw [← dist_eq_norm]; exact dist_le_diam_of_mem hB (subset_closure hx) ha)
  have he := w.local_bound (by decide) hS (M.T i).compactCell.measurableSet v
  filter_upwards [h i v hv] with x hx
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hr)
  refine hx.trans ((mul_le_mul_of_nonneg_left he hc.le).trans ?_)
  have hb : 0 < logCost (diam (closure (Ω : Set (E 2)))) ell :=
    zero_lt_two.trans_le (logCost_ge _ _)
  rw [cost,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hL.le]
  exact le_of_eq (by ring)

def exponent (d : ℕ) : ℝ := ((d:ℝ)-2)/2

theorem exponent_pos (hd : 3 ≤ d) : 0 < exponent d := by
  unfold exponent
  linarith [show 3 ≤ (d:ℝ) by exact_mod_cast hd]

theorem scaling {t μ : ℝ} (hd : 3 ≤ d) (hm : 0 < μ) (ht : μ ≤ t) :
    t^2 ≤ (μ ^ (-exponent d))^2 * t^d := by
  have h := hm.trans_le ht
  calc
    t^2 = (t ^ (-exponent d))^2 * t^d := by
      rw [← Real.rpow_mul_natCast h.le,← Real.rpow_natCast (x := t) d,
        ← Real.rpow_add h, show -exponent d * ((2:ℕ):ℝ) + d = ((2:ℕ):ℝ) by
          unfold exponent
          push_cast
          ring,Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg h.le _)
      (Real.rpow_le_rpow_of_nonpos hm ht (neg_nonpos.mpr (exponent_pos hd).le)) 2)
        (by positivity)

theorem LocalBound.high_dim (hd : 3 ≤ d) (h : LocalBound M k c) (hc : 0 < c)
    (v : H01 Ω) (hv : v ∈ (M.pkStage k).V) :
    physicalEssentialSup Ω v ≠ ⊤ ∧ (physicalEssentialSup Ω v).toReal ≤
      Real.sqrt (32*c) * M.minDiameter ^ (-exponent d) * ‖H01_gradient Ω v‖ := by
  have hm := (diameters_pos (by omega) M).1
  apply on_cells M v (by positivity)
  intro i
  obtain ⟨a,_,hS⟩ := cell_ball M i
  have ht := (cell_diameter_bounds M i).1
  have hr := hm.trans_le ht
  have he := high hd hr hS (M.T i).compactCell.measurableSet v
  filter_upwards [h i v hv] with x hx
  apply le_of_mul_le_mul_right _ (pow_pos hr d)
  refine hx.trans ((mul_le_mul_of_nonneg_left he hc.le).trans ?_)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  have hs := scaling hd hm ht
  convert! mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 32*c*‖H01_gradient Ω v‖^2 by positivity) using 1 <;> ring

end RitzPk.LocalEnergy
