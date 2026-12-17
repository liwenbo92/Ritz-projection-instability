import RitzPk.CopiesV9Supply
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.PlanarV5.Copies
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric InnerProductSpace
open scoped Classical ENNReal Topology Distributions ContDiff
local notation "V" => E 2
open Completion
variable {Ω : TopologicalSpace.Opens V} {G : PhysicalFrameGeometry 2}

open LocalEnergy

def rate (τ : ℝ) (j : ℕ) :=
  (1+Real.sqrt (1+(j:ℝ))*(Real.sqrt 2)^j)*τ^(2*j)

theorem rate_zero {τ : ℝ} (hp : 0 < τ) (ht : τ < 1/2) :
    Tendsto (rate τ) atTop (𝓝 0) := by
  have hu : 2*τ^2 < 1 := by nlinarith
  have hh : Tendsto (fun j : ℕ => 2*(2*τ^2)^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hu).const_mul 2
  apply squeeze_zero (fun j => by unfold rate; positivity) _ hh
  intro j
  have hb : 1+(j:ℝ) ≤ (2:ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,Nat.cast_succ]; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hs : Real.sqrt (1+(j:ℝ)) ≤ (Real.sqrt 2)^j := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),← pow_mul,mul_comm j 2,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    exact hb
  rw [rate,pow_mul,mul_pow 2 (τ^2),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hw := mul_le_mul_of_nonneg_right hs (show 0 ≤ (Real.sqrt 2)^j by positivity)
  rw [← mul_pow,← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hw
  linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem bound {τ δ C b E κ : ℝ} (ht : 0 < τ) (hd : 0 < δ) (hc : 0 < C)
    (hb : 0 < b) (he : 0 ≤ E) (hΩ : Bornology.IsBounded (Ω : Set V)) (hne : (Ω : Set V).Nonempty)
    (M : BoundaryFittedMesh Ω) (hk : M.ShapeBound κ) (w : TestFunction Ω ℝ ⊤) (j : ℕ)
    (hl : 1+|Real.log M.minDiameter| ≤ b*(1+(j:ℝ)))
    (hg : ‖H01_gradient Ω (H01_test Ω w)‖ = E*(Real.sqrt 2)^j)
    (hw : |errorSize M hΩ w - outputSize M hΩ w| ≤ 1)
    (hh : (δ/C)^2 ≤ M.maxDiameter^2 * maxHessian w * τ^(2*j)) :
    errorSize M hΩ w / (M.maxDiameter^2 * maxHessian w) ≤
      ((1+Real.sqrt (energyCost Ω κ*b)*E)/(δ/C)^2)*rate τ j := by
  have hκ : 0 ≤ energyCost Ω κ := by
    have hl' : 0 < domainLog Ω := zero_lt_two.trans_le (logCost_ge _ _)
    have hu := area_unit_pos
    unfold energyCost
    positivity
  have h := projection_squared M hΩ hne hk (H01_test Ω w)
  rw [hg] at h
  have hu : outputSize M hΩ w ≤ Real.sqrt (energyCost Ω κ*b)*E*
      (Real.sqrt (1+(j:ℝ))*(Real.sqrt 2)^j) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    refine h.trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hκ) (sq_nonneg _)).trans_eq (by ring)
  have hv : 0 < M.maxDiameter^2 * maxHessian w := pos_of_mul_pos_left
    ((show 0 < (δ/C)^2 by positivity).trans_le hh) (by positivity)
  let A := 1+Real.sqrt (energyCost Ω κ*b)*E
  let B := 1+Real.sqrt (1+(j:ℝ))*(Real.sqrt 2)^j
  have hf : errorSize M hΩ w ≤ A*B := by
    unfold A B
    linarith only [hu,(abs_le.mp hw).2,show 0 ≤ Real.sqrt (energyCost Ω κ*b)*E by positivity,
      show 0 ≤ Real.sqrt (1+(j:ℝ))*(Real.sqrt 2)^j by positivity]
  apply (div_le_iff₀ hv).mpr
  refine hf.trans ?_
  calc
    _ = (A*B/(δ/C)^2)*(δ/C)^2 := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by unfold A B; positivity :
      0 ≤ A*B/(δ/C)^2)).trans_eq (by unfold A B rate; ring)

end RitzPk.PlanarV5.Copies
end
