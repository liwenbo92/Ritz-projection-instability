import RitzPk.TubeV9Extend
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

namespace Height

def bound (X : Base Ω) (K : ℝ≥0) : ℝ≥0 :=
  ⟨max (cost X K) (1+loss X),le_max_of_le_right (by linarith [loss_nonneg X])⟩

variable [NeZero d]
theorem both (x y : E d) :
    dist (Z.lift x) (Z.lift y) ≤ bound X K * dist x y ∧
    dist x y ≤ bound X K * dist (Z.lift x) (Z.lift y) := by
  have h : 1+loss X ≤ (bound X K : ℝ) := le_max_right _ _
  have h' : cost X K ≤ (bound X K : ℝ) := le_max_left _ _
  by_cases hx : x ∈ band X.B
  · obtain ⟨p,hp,s,hs,rfl⟩ := hx
    rw [Z.on_ray hp hs]
    by_cases hy : y ∈ band X.B
    · obtain ⟨q,hq,t,ht,rfl⟩ := hy
      rw [Z.on_ray hq ht]
      obtain ⟨u,w⟩ := Z.times hp hq s t
      exact ⟨(compare hp hq hs ht (Z.stays hq ht) u).trans
        (mul_le_mul_of_nonneg_right h' dist_nonneg),
        (compare hp hq (Z.stays hp hs) (Z.stays hq ht) ht w).trans
        (mul_le_mul_of_nonneg_right h' dist_nonneg)⟩
    rw [Z.off hy]
    exact ⟨(Z.cross hp hy s).1.trans (mul_le_mul_of_nonneg_right h dist_nonneg),
      (Z.cross hp hy s).2.trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩
  rw [Z.off hx,dist_comm x y,dist_comm x (Z.lift y)]
  by_cases hy : y ∈ band X.B
  · obtain ⟨p,hp,s,hs,rfl⟩ := hy
    rw [Z.on_ray hp hs]
    exact ⟨(Z.cross hp hx s).1.trans (mul_le_mul_of_nonneg_right h dist_nonneg),
      (Z.cross hp hx s).2.trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩
  rw [Z.off hy]
  have a := le_mul_of_one_le_left (dist_nonneg (x := y) (y := x))
    (show 1 ≤ (bound X K : ℝ) by linarith [loss_nonneg X])
  exact ⟨a,a⟩

def equiv : E d ≃ E d :=
  Equiv.ofBijective Z.lift ⟨fun x y h => dist_le_zero.mp (by
    have a := (Z.both x y).2
    rwa [h,dist_self,mul_zero] at a),Z.onto⟩

theorem reverse : LipschitzWith (bound X K) Z.equiv.symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := (Z.both (Z.equiv.symm x) (Z.equiv.symm y)).2
  change _ ≤ _ * dist (Z.equiv _) (Z.equiv _) at h
  rwa [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at h

def home : E d ≃ₜ E d :=
  ⟨Z.equiv,(LipschitzWith.of_dist_le_mul (K := bound X K) (f := Z.lift)
    (fun x y => (Z.both x y).1)).continuous,Z.reverse.continuous⟩

theorem at_zero {p : E d} (hp : X.B.g p = 0) :
    Z.home p = X.A.ray p (Z.z p) := by
  have h := Z.on_ray hp (show |(0:ℝ)| ≤ X.B.T by rw [abs_zero]; exact X.B.time_pos.le)
  have he : Z.v p 0 = Z.z p := by
    rw [v,vertical,X.W.chi 0 (by rw [abs_zero]; linarith [X.B.time_pos]),one_mul,zero_add]
  rw [he,show X.A.ray p 0 = p by simp [RoughGauge.ray]] at h
  exact h

theorem graph :
    frontier (Z.home '' (X.B.proxy : Set (E d))) =
      (fun p => X.A.ray p (Z.z p)) '' {p | X.B.g p = 0} := by
  rw [← Homeomorph.image_frontier,show frontier (X.B.proxy : Set (E d)) = {p | X.B.g p = 0} from Set.ext X.B.proxy_edge]
  apply Set.image_congr
  · exact fun p hp => Z.at_zero hp
end Height
end RitzPk.FitV9.Tube
end
