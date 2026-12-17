import RitzPk.V05Sources
import RitzPk.V05Schedule
import RitzPk.ShellV5Chain
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Completion.Inputs
open scoped Classical ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open Completion.AffineInsertionScale

theorem gain_real {c D : ℝ} (hc : 0 < c) (hD : 0 < D)
    {H h e : ℕ → ℝ} (hh : ∀ i, 0 < H i)
    (hl : ∀ i : ℕ, 1 ≤ i → 1+|Real.log (h i)| ≤ D*(1+(i:ℝ)))
    (he : ∀ i : ℕ, 1 ≤ i → c*H i^2*(3/2:ℝ)^i ≤ e i)
    (p : ℝ) : Tendsto (fun i => e i/(H i^2*(1+|Real.log (h i)|)^p)) atTop atTop := by
  obtain ⟨n,hn⟩ := exists_nat_gt p
  apply tendsto_atTop_mono' _ _ (gain_rate hc hD hh hl he n)
  filter_upwards [eventually_ge_atTop 1] with i hi
  have h1 : 1 ≤ 1+|Real.log (h i)| := by simp
  have h2 := Real.rpow_le_rpow_of_exponent_le h1 hn.le
  rw [Real.rpow_natCast] at h2
  have hv := hh i
  have hp : 0 ≤ e i := le_trans (by positivity) (he i hi)
  exact div_le_div_of_nonneg_left hp (by positivity) (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))

def AtScale (hd : 2 ≤ d) (f : TestFunction (box d) ℝ ⊤)
    (κ a b c : ℝ) (m n : ℕ) (M : BoundaryFittedMesh (box d)) : Prop :=
  M.ShapeBound κ ∧ a*dyadic m*(1/16:ℝ)^n ≤ M.minDiameter ∧ M.maxDiameter ≤ b*dyadic m ∧
    c*M.maxDiameter^2*(3/2:ℝ)^n ≤ error hd (box_bounded d) M
      (BaireInput.ofTest (source f (dyadic_pos m) (dyadic_le_one m)))

def bundle (f : TestFunction (box d) ℝ ⊤) (m k i : ℕ) :=
  BaireInput.ofTest (source f (dyadic_pos (m+k*i)) (dyadic_le_one _))

theorem family_of_scales (hd3 : 3 ≤ d) (f : TestFunction (box d) ℝ ⊤)
    (hn : ∀ x, 0 ≤ f x) (hp : ∃ x, 0 < f x) (hu : UnitHessian f)
    {κ a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hmesh : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∃ M, AtScale (by omega) f κ a b c m n M)
    {Λ ν : ℝ} (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∃ (m k : ℕ) (D : ℝ) (M : ℕ → BoundaryFittedMesh (box d)),
      1 ≤ m ∧ 4 < (k:ℝ)*(ν-1) ∧ 0 < D ∧
      (∀ i, 1 ≤ i → AtScale (by omega) f κ a b c (m+k*i) i (M i)) ∧
      Tendsto (fun i => (M i).maxDiameter) atTop (𝓝 0) ∧
      (∀ i : ℕ, 1 ≤ i → Λ*(M i).maxDiameter^ν ≤ (M i).minDiameter ∧
        logH (M i) ≤ D*(1+(i:ℝ))) ∧
      (∀ p : ℝ, Tendsto (fun i => error (by omega) (box_bounded d) (M i) (bundle f m k i) /
        ((M i).maxDiameter^2 * (logH (M i))^p)) atTop atTop) ∧
      FixedOn (by omega) M (bundle f m k) := by
  obtain ⟨m,k,D,hm,hk,hD,ht,hbound⟩ := linear_schedule ha hb hΛ hν
  choose M hM using fun i => hmesh (m+k*i) (max 1 i) (by omega) (by omega)
  have hs (i : ℕ) (hi : 1 ≤ i) : AtScale (by omega) f κ a b c (m+k*i) i (M i) := by
    simpa only [max_eq_right hi] using hM i
  have hh (i) : 0 < (M i).maxDiameter :=
    ((mul_pos (mul_pos ha (dyadic_pos _)) (pow_pos (by norm_num : (0:ℝ)<1/16) _)).trans_le
      (hM i).2.1).trans_le (((M i).maxDiameter_isGreatest ⟨_,center_inside d⟩).2
        ((M i).minDiameter_isLeast ⟨_,center_inside d⟩).1)
  have hlog (i : ℕ) (hi : 1 ≤ i) :=
    (hbound i _ _ (((M i).maxDiameter_isGreatest ⟨_,center_inside d⟩).2
      ((M i).minDiameter_isLeast ⟨_,center_inside d⟩).1) (hs i hi).2.1 (hs i hi).2.2.1).2.2
  have hf : Tendsto (fun i => (M i).maxDiameter) atTop (𝓝 0) :=
    squeeze_zero (fun i => (hh i).le) (fun i => (hM i).2.2.1)
      (by simpa only [mul_zero] using ht.const_mul b)
  refine ⟨m,k,D,M,hm,hk,hD,hs,hf,hlog,?_,?_⟩
  · exact gain_real hc hD hh (fun i hi => (hlog i hi).2) (fun i hi => (hs i hi).2.2.2)
  · exact fixed_on_box (by omega) M f hn hp hu (fun _ => dyadic_pos _) (fun _ => dyadic_le_one _)
      ht hh hc hD (fun i hi => (hlog i hi).2) (fun i hi => (hs i hi).2.2.2)

end RitzPk.CornerV5
