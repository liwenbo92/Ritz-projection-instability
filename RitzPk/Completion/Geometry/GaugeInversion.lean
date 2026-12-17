import RitzPk.Completion.Geometry.GaugeMetric
import RitzMain.Realization.HostPerturbationGeometry
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}
  (B : GaugeLevel A)

theorem displacement_lip (t : ℝ) (ht : |t| ≤ B.T) :
    LipschitzWith (1/2 : ℝ≥0) (fun x => t • A.V x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  exact (B.shift_error ht x y).trans
    (mul_le_mul_of_nonneg_right (B.tiny.trans (by norm_num)) dist_nonneg)

variable [NeZero d]

/-- The choice is immaterial because the pointwise identity fixes the map. -/
def ambient (t : ℝ) (ht : |t| ≤ B.T) : E d ≃ₜ E d :=
  Classical.choose (Collar.exists_halfLipschitz_ambientHomeomorph (B.displacement_lip t ht))

theorem ambient_apply (t : ℝ) (ht : |t| ≤ B.T) (x : E d) :
    B.ambient t ht x = A.ray x t :=
  (Classical.choose_spec
    (Collar.exists_halfLipschitz_ambientHomeomorph (B.displacement_lip t ht))).1 x

theorem ambient_lip (t : ℝ) (ht : |t| ≤ B.T) :
    LipschitzWith (1 + 1/2 : ℝ≥0) (B.ambient t ht) :=
  (Classical.choose_spec
    (Collar.exists_halfLipschitz_ambientHomeomorph (B.displacement_lip t ht))).2.1

theorem inverse_lip (t : ℝ) (ht : |t| ≤ B.T) :
    LipschitzWith (2 : ℝ≥0) (B.ambient t ht).symm :=
  (Classical.choose_spec
    (Collar.exists_halfLipschitz_ambientHomeomorph (B.displacement_lip t ht))).2.2

theorem ray_inverse (t : ℝ) (ht : |t| ≤ B.T) (x : E d) :
    A.ray ((B.ambient t ht).symm x) t = x := by
  rw [← B.ambient_apply t ht,Homeomorph.apply_symm_apply]

theorem inverse_move (t : ℝ) (ht : |t| ≤ B.T) (x : E d) :
    dist x ((B.ambient t ht).symm x) ≤ |t| * A.L := by
  have h := A.ray_dist ((B.ambient t ht).symm x) t
  rw [B.ray_inverse] at h
  exact h

/-- Compare q = F_t⁻¹ x and F_s⁻¹ x via the 2-Lipschitz inverse at s.
The forward comparison costs only the time change at the single point q. -/
theorem inverse_time {s t : ℝ} (hs : |s| ≤ B.T) (ht : |t| ≤ B.T) (x : E d) :
    dist ((B.ambient s hs).symm x) ((B.ambient t ht).symm x) ≤
      (2 * (A.L:ℝ)) * dist s t := by
  let q := (B.ambient t ht).symm x
  have hq : A.ray q t = x := B.ray_inverse t ht x
  have htime := A.ray_dist_time q s t
  rw [hq,dist_comm] at htime
  have h := (B.inverse_lip s hs).dist_le_mul x (B.ambient s hs q)
  rw [Homeomorph.symm_apply_apply,B.ambient_apply,NNReal.coe_ofNat] at h
  calc
    _ ≤ 2 * dist x (A.ray q s) := h
    _ ≤ 2 * (|s-t| * A.L) := mul_le_mul_of_nonneg_left htime (by norm_num)
    _ = _ := by rw [Real.dist_eq]; ring

/-- A total function for the interval argument. Only the closed-interval
restriction is used or claimed to be continuous. -/
def inversePath (x : E d) (t : ℝ) : E d :=
  if ht : |t| ≤ B.T then (B.ambient t ht).symm x else x

theorem inversePath_eq (x : E d) {t : ℝ} (ht : |t| ≤ B.T) :
    B.inversePath x t = (B.ambient t ht).symm x := by
  exact dif_pos ht

theorem inversePath_lipschitz (x : E d) :
    LipschitzOnWith (2*A.L) (B.inversePath x) (Icc (-B.T) B.T) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  have hs' : |s| ≤ B.T := abs_le.mpr hs
  have ht' : |t| ≤ B.T := abs_le.mpr ht
  rw [B.inversePath_eq x hs',B.inversePath_eq x ht',NNReal.coe_mul,NNReal.coe_ofNat]
  exact B.inverse_time hs' ht' x

theorem inversePath_continuous (x : E d) :
    ContinuousOn (B.inversePath x) (Icc (-B.T) B.T) :=
  (B.inversePath_lipschitz x).continuousOn

/-- A point whose two pullbacks straddle the level lies on a ray from
that level. Equality at either endpoint, including a = b, is allowed. -/
theorem cross {a b : ℝ} (ha : |a| ≤ B.T) (hb : |b| ≤ B.T) (hab : a ≤ b)
    (x : E d) (hu : 0 ≤ B.g ((B.ambient a ha).symm x))
    (hv : B.g ((B.ambient b hb).symm x) ≤ 0) :
    ∃ p : E d, ∃ t ∈ Icc a b, B.g p = 0 ∧ x = A.ray p t := by
  let F := B.g ∘ B.inversePath x
  have hsub : Icc a b ⊆ Icc (-B.T) B.T := by
    intro t ht
    exact ⟨(abs_le.mp ha).1.trans ht.1,ht.2.trans (abs_le.mp hb).2⟩
  have hc : ContinuousOn F (Icc a b) :=
    B.smooth.continuous.comp_continuousOn ((B.inversePath_continuous x).mono hsub)
  have ha' : 0 ≤ F a := by
    change 0 ≤ B.g (B.inversePath x a)
    rw [B.inversePath_eq x ha]
    exact hu
  have hb' : F b ≤ 0 := by
    change B.g (B.inversePath x b) ≤ 0
    rw [B.inversePath_eq x hb]
    exact hv
  obtain ⟨t,ht,hzero⟩ : ∃ t ∈ Icc a b, F t = 0 :=
    intermediate_value_Icc' hab hc ⟨hb',ha'⟩
  have htime : |t| ≤ B.T := abs_le.mpr (hsub ht)
  refine ⟨B.inversePath x t,t,ht,hzero,?_⟩
  rw [B.inversePath_eq x htime,B.ray_inverse]

end RitzPk.Completion.Geometry.P18.GaugeLevel
