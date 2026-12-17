import RitzPk.TubeV9True
import RitzPk.Completion.Geometry.CellwiseDerivative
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
variable (B : GaugeLevel A) [NeZero d]

theorem smooth_inv (s : ℝ) (hs : |s| ≤ B.T) :
    ContDiff ℝ ∞ (B.ambient s hs).symm := by
  let F := B.ambient s hs
  have hf : ContDiff ℝ ∞ F := by
    have he : ⇑F = fun x => x + s • A.V x := funext (B.ambient_apply s hs)
    rw [he]
    exact contDiff_id.add (A.smooth.const_smul s)
  have low (x : E d) (_ : x ∈ (univ : Set (E d))) (y : E d) (_ : y ∈ (univ : Set (E d))) :
      dist x y ≤ (2:ℝ) * dist (F x) (F y) := by
    have a := (B.inverse_lip s hs).dist_le_mul (F x) (F y)
    change dist (F.symm (F x)) (F.symm (F y)) ≤ _ at a
    simpa using a
  rw [contDiff_iff_contDiffAt]
  intro x
  obtain ⟨D,hD⟩ := CellwiseLift.nonsingular_on_closed_cell
    (by simp : (univ : Set (E d)) ⊆ closure (interior univ))
    isOpen_univ (subset_univ _) ((hf.of_le (by simp)).contDiffOn) low (mem_univ (F.symm x))
  have hd := (hf.differentiable (by simp) (F.symm x)).hasFDerivAt
  rw [hD] at hd
  exact F.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := D) (mem_univ _) hd (hf.contDiffAt)

theorem inner_regular (s : ℝ) (hs : |s| ≤ B.T) (m : ℕ) :
    HasOneSidedRegularBoundary (B.ambient s hs '' (B.proxy : Set (E d))) m := by
  let F := B.ambient s hs
  have he : F '' (B.proxy : Set (E d)) = {x | (B.g ∘ F.symm) x < 0} := by
    ext x
    change _ ↔ F.symm x ∈ (B.proxy : Set (E d))
    exact ⟨by rintro ⟨y,hy,rfl⟩; simpa using hy,fun h => ⟨_,h,F.apply_symm_apply x⟩⟩
  rw [he]
  refine smooth_sublevel _ (B.smooth.comp (smooth_inv B s hs)) ?_ _
  intro z hz
  let v := A.V (F.symm z)
  refine ⟨v,A.c/2,A.r/4,half_pos A.c_pos,div_pos A.r_pos (by norm_num),?_⟩
  intro y hy t ht ht'
  have hi (x y : E d) : dist (F.symm x) (F.symm y) ≤ 2 * dist x y := by
    simpa [F] using (B.inverse_lip s hs).dist_le_mul x y
  have h1 : A.c*t ≤ B.g (F.symm y + t • v) - B.g (F.symm y) :=
    B.increase _ (B.near_zero hz) _ (by linarith [hi y z]) t ht.le (by linarith [A.r_pos])
  let w := F.symm (y+t • v)
  have hw : dist (F.symm y) w ≤ 2*t*A.L := by
    refine (hi _ _).trans ?_
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.size _) ht.le) (by norm_num)
  have err : dist (F.symm y+t • v) w ≤ A.c*t/8 := by
    have a : F.symm y + t • v + s • A.V (F.symm y) = y+t • v := by
      rw [add_right_comm]
      exact congrArg (· + t • v) (B.ray_inverse s hs y)
    have b : w + s • A.V w = y+t • v := B.ray_inverse s hs _
    rw [← dist_add_right _ w (s • A.V (F.symm y)),a,← b,dist_add_left,dist_comm]
    apply (B.shift_error hs _ _).trans
    apply (mul_le_mul_of_nonneg_left hw (mul_nonneg B.time_pos.le A.L_pos.le)).trans
    linarith only [mul_le_mul_of_nonneg_right B.inverse_budget ht.le]
  change A.c / 2 * t ≤ B.g w - B.g (F.symm y)
  linarith [B.lip (F.symm y+t • v) w,mul_pos A.c_pos ht]
end RitzPk.FitV9.Tube
end
