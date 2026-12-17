import RitzPk.SphereV9Smooth
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace RitzPk.FitV9.Shell.Radial
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public Presentation
open RitzMain.Geometry.AffineInterpolation RitzMain.Geometry.OrderedRefinement
open scoped Classical Topology RealInnerProductSpace NNReal ContDiff
variable {d : ℕ}
local notation "P" => Fin d → ℝ
local notation "Perm" => Equiv.Perm (Fin d)

theorem outside {Ω : TopologicalSpace.Opens (E d)} {x n : E d}
    (hn : IsOutwardNormal Ω x n) {v : E d} (hv : 0 < Inner.inner ℝ n v) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • v ∉ (Ω : Set (E d)) := by
  obtain ⟨hnunit,O,f,a,hO,hxO,hf,hfz,ha,hside,hgradient⟩ := hn
  have hdf : HasFDerivAt f (a • innerSL ℝ n) x := by
    rw [← Matched.fderiv_eq_smul_inner_of_gradient hgradient]
    exact ((hf.contDiffAt (hO.mem_nhds hxO)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hnegative : (a • innerSL ℝ n) v > 0 := by
    change 0 < a* Inner.inner ℝ n v
    exact mul_pos ha hv
  have hslope := (directional_slope_tendsto hdf v).eventually
    (Ioi_mem_nhds hnegative)
  have hray : Tendsto (fun t : ℝ => x+t • v) (𝓝[>] 0) (𝓝 x) := by
    have hc : ContinuousAt (fun t : ℝ => x+t • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa only [zero_smul,add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hslope,hray.eventually (hO.mem_nhds hxO)]
    with t ht hsl htO
  intro hm
  have h' := (hside _ htO).mp hm
  simp only [hfz,sub_zero] at hsl
  exact (mul_neg_of_pos_of_neg (inv_pos.mpr ht) h').not_gt hsl

theorem test {m n : E d} (hm : ‖m‖ = 1) (hn : ‖n‖ = 1) (he : m ≠ n) :
    Inner.inner ℝ n (m-n) < 0 ∧ 0 < Inner.inner ℝ m (m-n) := by
  have h := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he))
  rw [norm_sub_sq_real,hm,hn,real_inner_comm n m] at h
  rw [inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    hm,hn,real_inner_comm n m]
  constructor <;> linarith

theorem on_box {x n : E d} (hx : x ∈ cube d) (i : Fin d) (a : ℝ) (ha : |a| = 1)
    (hi : x i = a) (hn : IsOutwardNormal (region d) x n) : (-a) • e i = n := by
  by_contra he
  let v := n - (-a) • e i
  obtain ⟨hw,hu⟩ := test hn.1 (by rw [norm_smul]; simp [e,ha]) (Ne.symm he)
  change Inner.inner ℝ ((-a) • e i) v < 0 at hw
  simp [inner_smul_left,e,EuclideanSpace.inner_single_left] at hw
  have ht : Tendsto (fun t : ℝ => x+t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x+t • v) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  obtain ⟨t,ht',hout,hin⟩ := (eventually_mem_nhdsWithin.and ((outside hn hu).and
    (ht.eventually (isOpen_ball.mem_nhds (inner d hx))))).exists
  apply hout
  refine ⟨hin,fun hh => ?_⟩
  have hb : |x i + t*v i| ≤ 1 := hh i
  rw [hi,abs_le] at hb
  change 0 < t at ht'
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ha with h|h <;>
    rw [h] at hb hw <;> nlinarith

theorem on_outer {x n : E d} (hx : x ∈ sphere 0 (d+3:ℝ))
    (hn : IsOutwardNormal (region d) x n) : (d+3:ℝ)⁻¹ • x = n := by
  rw [mem_sphere,dist_zero_right] at hx
  have hp : (0:ℝ) < d+3 := by positivity
  by_contra he
  obtain ⟨hw,hu⟩ := test (by rw [norm_smul,hx,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    inv_mul_cancel₀ hp.ne']) hn.1 he
  let v := (d+3:ℝ)⁻¹ • x - n
  change 0 < Inner.inner ℝ ((d+3:ℝ)⁻¹ • x) v at hu
  rw [inner_smul_left] at hu
  have h : 0 < Inner.inner ℝ x v := pos_of_mul_pos_right hu (inv_pos.mpr hp).le
  obtain ⟨t,ht,hin⟩ := (eventually_mem_nhdsWithin.and
    (Matched.outwardNormal_eventually_ray_inside hn hw)).exists
  have h' : ‖x+t • v‖ < d+3 := by simpa only [mem_ball,dist_zero_right] using hin.1
  have hb := pow_lt_pow_left₀ h' (norm_nonneg _) (show (2:ℕ) ≠ 0 by decide)
  rw [norm_add_sq_real,hx,inner_smul_right] at hb
  change 0 < t at ht
  nlinarith [sq_nonneg ‖t • v‖,mul_pos ht h]

end RitzPk.FitV9.Shell.Radial
end
