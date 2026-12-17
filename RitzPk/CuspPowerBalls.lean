import RitzPk.CuspRadial
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Uniform power-thickness balls, including the cap

From a point (s,y) of the closed cusp, put b = 1 - 2a and use the
center (a+b s, b^p y). The axial margins are at least a. Superadditivity
of the p-th power creates transverse clearance (a/2)^p throughout an
axial neighborhood of size a/2. Bernoulli's inequality controls the
displacement even at the far cap.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Cusp
open RitzMain.Analysis.Sobolev Set Metric Completion Completion.Public
open scoped Topology

variable {n : ℕ} {p a : ℝ} {z : E (n+2)}

def compressed (p a : ℝ) (z : E (n+2)) :=
  axial n (a+(1-2*a)*z X) + (1-2*a)^p • transverse z

theorem compressed_X (p a : ℝ) (z : E (n+2)) :
    compressed p a z X = a+(1-2*a)*z X := by
  rw [compressed,PiLp.add_apply,axial_X,PiLp.smul_apply,transverse_X,smul_zero,add_zero]

theorem transverse_compressed (p a : ℝ) (z : E (n+2)) :
    transverse (compressed p a z) = (1-2*a)^p • transverse z := by
  rw [transverse,compressed_X,compressed,add_sub_cancel_left]

theorem compressed_dist (hp : 1 < p) (hz : z ∈ closure (radial n p hp : Set _))
    (ha : 0 < a) (ha' : a < 1/2) :
    dist (compressed p a z) z ≤ a + 2*p*a := by
  obtain ⟨hs,hs',hy⟩ := radial_weak hz
  have hy' := hy.trans (Real.rpow_le_one hs hs' (zero_le_one.trans hp.le))
  have hb : 0 ≤ 1-2*a := by linarith
  have hb' := Real.rpow_le_one hb (by linarith) (zero_le_one.trans hp.le)
  have hbern := one_add_mul_self_le_rpow_one_add (show -1 ≤ -(2*a) by linarith) hp.le
  rw [← sub_eq_add_neg] at hbern
  have hax : |a+(1-2*a)*z X - z X| ≤ a := by
    apply abs_le.mpr
    constructor <;> nlinarith
  have hd : ‖(1-2*a)^p • transverse z - transverse z‖ ≤ 2*p*a := by
    rw [show (1-2*a)^p • transverse z - transverse z = ((1-2*a)^p - 1) • transverse z from
      by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hb')]
    exact (mul_le_of_le_one_right (by linarith) hy').trans (by linarith)
  have he : compressed p a z - z =
      (axial n (a+(1-2*a)*z X) - axial n (z X)) +
      ((1-2*a)^p • transverse z - transverse z) := by
    unfold compressed
    have h : axial n (z X) + transverse z = z := by unfold transverse; abel
    calc
      _ = axial n (a+(1-2*a)*z X) + (1-2*a)^p • transverse z -
          (axial n (z X) + transverse z) := by rw [h]
      _ = _ := by abel
  rw [dist_eq_norm,he]
  apply (norm_add_le _ _).trans
  rw [← dist_eq_norm,axial_dist]
  exact add_le_add hax hd

theorem compressed_ball (hp : 1 < p) (hz : z ∈ closure (radial n p hp : Set _))
    (ha : 0 < a) (ha' : a < 1/2) :
    ball (compressed p a z) ((a/2)^p) ⊆ (radial n p hp : Set (E (n+2))) := by
  obtain ⟨hs,hs',hy⟩ := radial_weak hz
  have hb : 0 ≤ 1-2*a := by linarith
  have hr : (a/2)^p ≤ a/2 := Real.rpow_le_self_of_le_one (by linarith) (by linarith) hp.le
  intro w hw
  have hd := mem_ball.mp hw
  have hax := abs_lt.mp ((coord_dist w (compressed p a z) X).trans_lt (hd.trans_le hr))
  rw [compressed_X] at hax
  have hx : a/2 + (1-2*a)*z X < w X := by linarith [hax.1]
  have hl : 0 ≤ (1-2*a)*z X := mul_nonneg hb hs
  have hu : (1-2*a)*z X ≤ 1-2*a := mul_le_of_le_one_right hb hs'
  refine ⟨by linarith,by linarith [hax.2],?_⟩
  have ht : ‖transverse (compressed p a z)‖ ≤ ((1-2*a)*z X)^p := by
    rw [transverse_compressed,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hb p),Real.mul_rpow hb hs]
    exact mul_le_mul_of_nonneg_left hy (Real.rpow_nonneg hb _)
  calc
    ‖transverse w‖ ≤ dist (transverse w) (transverse (compressed p a z)) +
        ‖transverse (compressed p a z)‖ := by rw [dist_eq_norm]; exact norm_le_norm_sub_add _ _
    _ < (a/2)^p + ((1-2*a)*z X)^p :=
      add_lt_add_of_lt_of_le ((transverse_dist _ _).trans_lt hd) ht
    _ ≤ (a/2 + (1-2*a)*z X)^p :=
      Real.add_rpow_le_rpow_add (half_pos ha).le hl hp.le
    _ ≤ (w X)^p := Real.rpow_le_rpow (by linarith) hx.le (zero_le_one.trans hp.le)

/-- A uniform quantitative ball around every point of the closed cusp,
with no separate charts at the cap. -/
theorem radial_balls (hp : 1 < p) (hz : z ∈ closure (radial n p hp : Set _))
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    ∃ w : E (n+2), ball w ((1/(2*(2*p+2)))^p * r^p) ⊆
      (radial n p hp : Set _) ∩ ball z r := by
  let a := r/(2*p+2)
  have hP : 0 < 2*p+2 := by linarith
  have ha : 0 < a := div_pos hr hP
  have ha' : a < 1/2 := (div_lt_iff₀ hP).mpr (by linarith)
  have he : a*(2*p+2) = r := div_mul_cancel₀ _ hP.ne'
  have hρ : (1/(2*(2*p+2)))^p * r^p = (a/2)^p := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ 1/(2*(2*p+2))) hr.le]
    congr 1
    unfold a
    field_simp
  rw [hρ]
  refine ⟨compressed p a z,?_⟩
  intro w hw
  have hle := Real.rpow_le_self_of_le_one (half_pos ha).le (by linarith) hp.le
  have hw' := (mem_ball.mp hw).trans_le hle
  exact ⟨compressed_ball hp hz ha ha' hw,mem_ball.mpr
    ((dist_triangle w (compressed p a z) z).trans_lt
      (by linarith [compressed_dist hp hz ha ha']))⟩

theorem radial_thickness (n : ℕ) (hp : 1 < p) : PowerInteriorThickness (radial n p hp) p := by
  have hp' := zero_lt_one.trans hp
  exact ⟨(1/(2*(2*p+2)))^p,1,by positivity,zero_lt_one,fun _ hz _ hr hr' =>
    radial_balls hp (frontier_subset_closure hz) hr hr'⟩

theorem radial_gauge_upper (n : ℕ) (hp : 1 < p) : PowerThicknessGauge (radial n p hp) p :=
  (G13_power_thickness_iff_gauge (by omega) (radial_bounded n hp)
    (radial_nonempty n hp) p hp.le).mp (radial_thickness n hp)

end RitzPk.Cusp
