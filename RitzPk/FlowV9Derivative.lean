import RitzPk.TubeV9Main
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

open GaugeLevel
variable {X : Base Ω} {K : ℝ≥0} (Z : Height X K)

open Completion Completion.Geometry
variable (B : GaugeLevel A)

def cylinder (x : E d × ℝ) := (A.ray x.1 x.2,B.g x.1)

theorem cyl_smooth : ContDiff ℝ ∞ (cylinder B) :=
  A.ray_smooth.prodMk (B.smooth.comp contDiff_fst)

theorem based {p : E d} (hp : B.g p = 0) (q : E d)
    {s t : ℝ} (hs : |s| ≤ B.T) (ht : |t| ≤ B.T) :
    dist (p,s) (q,t) ≤ (tubeCost A * 2) * dist (cylinder B (p,s)) (cylinder B (q,t)) := by
  rw [Prod.dist_eq,Real.dist_eq,mul_assoc]
  let D := dist (A.ray p s) (A.ray q t)
  let e := B.T*A.L
  have hst : |s-t| ≤ 2*B.T := by
    linarith only [abs_sub s t,hs,ht]
  have hclose : dist (A.ray p (s-t)) q ≤ D + e*dist p q := by
    have he : A.ray p (s-t) + t • A.V p = A.ray p s := by
      rw [A.ray_step p (s-t) s,show s-(s-t)=t by ring]
    rw [← dist_add_right (A.ray p (s-t)) q (t • A.V p), he]
    apply (dist_triangle _ (A.ray q t) _).trans
    refine add_le_add le_rfl ?_
    rw [RoughGauge.ray,dist_add_left,dist_comm]
    exact B.shift_error ht p q

  let N := dist (cylinder B (p,s)) (cylinder B (q,t))
  have hn : D ≤ N := le_max_left _ _
  have hbq : |B.g q| ≤ N := by
    have a : dist (B.g p) (B.g q) ≤ N := le_max_right _ _
    simpa [hp,Real.dist_eq] using a
  have hu : dist p q ≤ 2*N + e*dist p q + |s-t| * A.L := by
    have hm := A.ray_dist p (s-t)
    rw [dist_comm] at hm
    linarith only [dist_triangle p (A.ray p (s-t)) q, hm,hclose,hn,abs_nonneg (B.g q),hbq]
  have hv : A.c * |s-t| ≤ 2 * (2*N + e*dist p q) := by
    apply (B.rise_from_zero hp hst).trans
    have h₁ := B.lip q (A.ray p (s-t))
    have h₂ := B.lip (A.ray p (s-t)) q
    rw [dist_comm q] at h₁
    obtain ⟨hl,hr⟩ := abs_le.mp hbq
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hl,hr,hclose,hn]
  have he : 0 ≤ e := mul_nonneg B.time_pos.le A.L_pos.le
  have hb : 16*e*A.L ≤ A.c := by unfold e; linarith only [B.inverse_budget]
  exact absorb A.c_pos A.c_le A.L_one he hb dist_nonneg
    (mul_nonneg (by norm_num) dist_nonneg) hu hv

private theorem lower {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : G} {S : Set G} {g : G → G} {L : ℝ}
    (hl : ∀ y ∈ S, dist x y ≤ L * dist (g x) (g y))
    (hx : x ∈ interior S) (hg : DifferentiableAt ℝ g x) (v : G) :
    ‖v‖ ≤ L * ‖fderiv ℝ g x v‖ := by
  have hray : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul,id_eq] using! ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ => g (x + t • v)) (fderiv ℝ g x v) 0 := by
    simpa only [Function.comp_def] using!
      hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hray (by simp)
  have hs : Tendsto (fun t : ℝ => t⁻¹ • (g (x + t • v) - g x)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ g x v)) := by
    simpa only [zero_add,zero_smul,add_zero] using hcomp.tendsto_slope_zero_right
  have hr : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa only [zero_smul,add_zero] using
      hray.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hstay : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ S :=
    hr.eventually (mem_interior_iff_mem_nhds.mp hx)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.mul hs.norm)
  filter_upwards [hpos,hstay] with t ht hxt
  have h := hl _ hxt
  rw [dist_comm x,dist_comm (g x)] at h
  rw [show dist (x+t • v) x = t * ‖v‖ by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]] at h
  change ‖v‖ ≤ L * ‖t⁻¹ • (g (x + t • v) - g x)‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),← dist_eq_norm]
  calc
    ‖v‖ = t⁻¹ * (t * ‖v‖) := by rw [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
    _ ≤ t⁻¹ * (L * dist (g (x + t • v)) (g x)) :=
      mul_le_mul_of_nonneg_left h (inv_pos.mpr ht).le
    _ = _ := mul_left_comm _ _ _

theorem nonsingular {p : E d} (hp : B.g p = 0) {s : ℝ} (hs : |s| < B.T) :
    ∃ D : (E d × ℝ) ≃L[ℝ] (E d × ℝ),
      HasFDerivAt (cylinder B) D.toContinuousLinearMap (p,s) := by
  let S := {x : E d × ℝ | |x.2| < B.T}
  have ho : IsOpen S := isOpen_lt continuous_snd.abs continuous_const
  have hg := (cyl_smooth B).differentiable (by simp) (p,s)
  let D := fderiv ℝ (cylinder B) (p,s)
  have hinj : Function.Injective D.toLinearMap := by
    intro u v huv
    change D u = D v at huv
    have h : ‖u-v‖ ≤ (tubeCost A * 2) * ‖D (u-v)‖ := lower
      (fun y hy => based B hp y.1 hs.le (le_of_lt hy)) (ho.interior_eq.symm ▸ (show (p,s) ∈ S from hs)) hg (u-v)
    rw [map_sub,huv,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj,LinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv,hg.hasFDerivAt⟩
end RitzPk.FitV9.Tube
end
