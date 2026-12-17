import RitzPk.Completion.Geometry.MatchedDomainAgreement
import RitzMain.Geometry.Coorientation
import Mathlib.Analysis.Calculus.Gradient.Basic

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Matched
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric
open scoped Topology

variable {d : ℕ} {Ω U : TopologicalSpace.Opens (E d)}

theorem fderiv_eq_smul_inner_of_gradient {f : E d → ℝ} {x n : E d} {a : ℝ}
    (hg : gradient f x=a • n) :
    fderiv ℝ f x=a • innerSL ℝ n := by
  ext v
  rw [← inner_gradient_left,hg]
  simp only [ContinuousLinearMap.smul_apply,innerSL_apply_apply,
    real_inner_smul_left,smul_eq_mul]

/-- Negative normal pairing gives an actual inward ray, solely from
the defining function in IsOutwardNormal. -/
theorem outwardNormal_eventually_ray_inside {x n : E d}
    (hn : IsOutwardNormal Ω x n) {v : E d} (hv : inner ℝ n v<0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • v ∈ (Ω : Set (E d)) := by
  obtain ⟨hnunit,O,f,a,hO,hxO,hf,hfz,ha,hside,hgradient⟩ := hn
  have hdf : HasFDerivAt f (a • innerSL ℝ n) x := by
    rw [← fderiv_eq_smul_inner_of_gradient hgradient]
    exact ((hf.contDiffAt (hO.mem_nhds hxO)).differentiableAt
      (by norm_num)).hasFDerivAt
  have hnegative : (a • innerSL ℝ n) v<0 := by
    change a*inner ℝ n v<0
    exact mul_neg_of_pos_of_neg ha hv
  have hslope := (directional_slope_tendsto hdf v).eventually
    (Iio_mem_nhds hnegative)
  have hray : Tendsto (fun t : ℝ => x+t • v) (𝓝[>] 0) (𝓝 x) := by
    have hc : ContinuousAt (fun t : ℝ => x+t • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa only [zero_smul,add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,hslope,hray.eventually (hO.mem_nhds hxO)]
    with t ht hsl htO
  apply (hside _ htO).mpr
  simp only [hfz,sub_zero] at hsl
  by_contra hnot
  have hnonneg : 0≤t⁻¹*f (x+t • v) :=
    mul_nonneg (inv_pos.mpr ht).le (le_of_not_gt hnot)
  exact (not_lt_of_ge hnonneg) hsl

/-- Every source inward direction has target normal pairing at most
the residual budget. This derives the orientation along with the angle.
No derivative of Z is used, even on the boundary. -/
theorem outward_halfspace_bound
    (Z : E d ≃ₜ E d) {c : ℝ} (hc : 0≤c)
    (hZ : Z '' (Ω : Set (E d))=(U : Set (E d)))
    (hres : ∀ x y, dist (Z x-x) (Z y-y)≤c*dist x y)
    {x n m : E d} (hn : IsOutwardNormal Ω x n)
    (hm : IsOutwardNormal U (Z x) m)
    {v : E d} (hv : inner ℝ n v<0) : inner ℝ m v≤c*‖v‖ := by
  by_contra hnot
  have hmargin : 0< inner ℝ m v-c*‖v‖ := sub_pos.mpr (lt_of_not_ge hnot)
  let L : ℝ := inner ℝ m v-c*‖v‖
  have hL : 0<L := hmargin
  have hvne : v≠0 := by intro h; rw [h,inner_zero_right] at hv; exact lt_irrefl _ hv
  have hvnorm : 0<‖v‖ := norm_pos_iff.mpr hvne
  obtain ⟨hmunit,O,f,a,hO,hZxO,hf,hfz,ha,hside,hgradient⟩ := hm
  have hdf : HasFDerivAt f (a • innerSL ℝ m) (Z x) := by
    rw [← fderiv_eq_smul_inner_of_gradient hgradient]
    exact ((hf.contDiffAt (hO.mem_nhds hZxO)).differentiableAt
      (by norm_num)).hasFDerivAt
  let η : ℝ := (a*L)/(2*(1+c)*‖v‖)
  have hη : 0<η := div_pos (mul_pos ha hL) (by positivity)
  have hray : Tendsto (fun t : ℝ => x+t • v) (𝓝[>] 0) (𝓝 x) := by
    have hc' : ContinuousAt (fun t : ℝ => x+t • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa only [zero_smul,add_zero] using hc'.tendsto.mono_left nhdsWithin_le_nhds
  have hZray : Tendsto (fun t : ℝ => Z (x+t • v)) (𝓝[>] 0) (𝓝 (Z x)) :=
    Z.continuous.continuousAt.tendsto.comp hray
  have herr := hZray.eventually (hdf.isLittleO.def hη)
  have hin := outwardNormal_eventually_ray_inside hn hv
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,htin,htO,hterr⟩ := (hpos.and
    (hin.and ((hZray.eventually (hO.mem_nhds hZxO)).and herr))).exists
  have htarget : Z (x+t • v) ∈ (U : Set (E d)) := by
    rw [← hZ]
    exact mem_image_of_mem Z htin
  have hft : f (Z (x+t • v))<0 := (hside _ htO).mp htarget
  let w : E d := Z (x+t • v)-Z x
  let e : E d := w-t • v
  have he : ‖e‖≤c*t*‖v‖ := by
    have h := hres (x+t • v) x
    have heq : e=(Z (x+t • v)-(x+t • v))-(Z x-x) := by
      dsimp only [e,w]
      abel
    rw [heq]
    simpa only [dist_eq_norm,add_sub_cancel_left,norm_smul,
      Real.norm_eq_abs,abs_of_pos ht,mul_assoc] using h
  have hpair : -(c*t*‖v‖)≤ inner ℝ m e := by
    have hnorm := norm_inner_le_norm (𝕜 := ℝ) m e
    have habs : |inner ℝ m e|≤c*t*‖v‖ := by
      have hh : |inner ℝ m e|≤‖e‖ := by
        simpa only [Real.norm_eq_abs,hmunit,one_mul] using hnorm
      exact hh.trans he
    exact (abs_le.mp habs).1
  have hwrep : w=t • v+e := by dsimp only [e]; abel
  have hmw : t*L≤ inner ℝ m w := by
    rw [hwrep,inner_add_right,inner_smul_right]
    dsimp only [L]
    linarith only [hpair]
  have hwnorm : ‖w‖≤(1+c)*t*‖v‖ := by
    calc
      ‖w‖ = ‖t • v+e‖ := congrArg norm hwrep
      _ ≤ ‖t • v‖+‖e‖ := norm_add_le _ _
      _ ≤ t*‖v‖+c*t*‖v‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
        exact add_le_add le_rfl he
      _ = (1+c)*t*‖v‖ := by ring
  have herror : |f (Z (x+t • v))-a*inner ℝ m w|≤η*‖w‖ := by
    simpa only [hfz,sub_zero,ContinuousLinearMap.smul_apply,
      innerSL_apply_apply,smul_eq_mul,Real.norm_eq_abs,w] using hterr
  have hbudget : η*‖w‖≤(a*L/2)*t := by
    calc
      η*‖w‖ ≤ η*((1+c)*t*‖v‖) := mul_le_mul_of_nonneg_left hwnorm hη.le
      _ = (a*L/2)*t := by
        dsimp only [η]
        field_simp [ne_of_gt hvnorm,show 1+c≠0 by positivity]
        <;> ring
  have hlinear := mul_le_mul_of_nonneg_left hmw ha.le
  have herrorLower := (abs_le.mp (herror.trans hbudget)).1
  have hpositive : 0<a*L*t := mul_pos (mul_pos ha hL) ht
  linarith only [hlinear,herrorLower,hpositive,hft]

/-- The complete signed estimate for two actual classical outward
normals. Applying the halfspace bound to m-n gives the factor two. -/
theorem outward_normal_dist_le
    (Z : E d ≃ₜ E d) {c : ℝ} (hc : 0≤c)
    (hZ : Z '' (Ω : Set (E d))=(U : Set (E d)))
    (hres : ∀ x y, dist (Z x-x) (Z y-y)≤c*dist x y)
    {x n m : E d} (hn : IsOutwardNormal Ω x n)
    (hm : IsOutwardNormal U (Z x) m) : dist m n≤2*c := by
  by_cases heq : m=n
  · simpa only [heq,dist_self] using mul_nonneg (by norm_num : (0 : ℝ)≤2) hc
  have hnunit := hn.1
  have hmunit := hm.1
  have hcomm : inner ℝ m n=inner ℝ n m := real_inner_comm n m
  have hsq : ‖m-n‖^2=2-2*inner ℝ n m := by
    rw [norm_sub_sq_real,hmunit,hnunit,hcomm]
    ring
  have hpos : 0<‖m-n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hpair : inner ℝ n (m-n)<0 := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hnunit]
    nlinarith [sq_pos_of_pos hpos]
  have hhalf := outward_halfspace_bound Z hc hZ hres hn hm hpair
  have hbound : ‖m-n‖^2≤(2*c)*‖m-n‖ := by
    rw [inner_sub_right,real_inner_self_eq_norm_sq,hmunit,hcomm] at hhalf
    nlinarith
  rw [dist_eq_norm]
  apply (mul_le_mul_iff_left₀ hpos).mp
  simpa only [pow_two] using hbound

end RitzPk.Completion.Geometry.Matched
