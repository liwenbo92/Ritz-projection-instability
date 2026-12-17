import RitzPk.BallsV9Choose
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace RitzPk.AffineInterior.Balls
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {r ell : ℝ}

theorem advance (hd : 2 ≤ d) {B : SuppliedMappedFamily Ω}
    {Λ ν α a q ρ β : ℝ} {N : ℕ} (hα : 0 < α) (ha : 0 < a) (hρ : 0 < ρ) (hu : ρ < 1)
    (hell : 0 < ell) (hr : 0 < r) (W : Clock B ell Λ ν α a q ρ β N) :
    ∃ V : Clock B ell Λ ν α a q ρ β N,
      ∀ j, 8*(B.mesh (V.index j)).maxDiameter ≤ rad r j := by
  obtain ⟨m,hm⟩ := ((dyadic_tendsto_zero.const_mul (8*ell)).eventually
    (ge_mem_nhds (show 8*ell*0 < r/16 by rw [mul_zero]; positivity))).exists
  refine ⟨{
    index := fun j => W.index (j+m)
    ready := fun _ => W.ready _
    cofinal := W.cofinal.comp (tendsto_add_atTop_nat m)
    time_nonneg := fun _ => W.time_nonneg _
    oldMinimum := fun _ => W.oldMinimum _
    hostMinimum := ?_
    energyGate := ?_
    linearConstant := W.linearConstant*(1+m)
    linearConstant_pos := by have := W.linearConstant_pos; positivity
    linearTime := ?_ },?_⟩
  · intro j
    have hp := (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (B.mesh (W.index (j+m)))).2
    exact (W.hostMinimum _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ.le hu.le (Nat.le_add_right j m)) (by positivity))
  · intro j
    exact (mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ ((j+m:ℕ):ℝ) by exact_mod_cast Nat.le_add_right j m)
      (by linarith [le_max_right (log₂ β) 0] : 0 ≤ max (log₂ β) 0+2)).trans (W.energyGate _)
  · intro j
    apply (W.linearTime (j+m)).trans
    rw [mul_assoc,Nat.cast_add]
    apply mul_le_mul_of_nonneg_left _ W.linearConstant_pos.le
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) j)]
  intro j
  let H := (B.mesh (W.index (j+m))).maxDiameter
  have hp : 0 < H := (Geometry.FixedChart.diameters_pos (by omega : 0 < d) _).2
  have he : ((j+m:ℕ):ℝ) ≤ log₂ (ell/H) := by
    refine le_trans ?_ (W.energyGate (j+m))
    exact le_mul_of_one_le_left (by positivity) (by linarith [le_max_right (log₂ β) 0])
  have hH : H ≤ ell*dyadic (j+m) := by
    calc
      H = ell*exp₂ (-log₂ (ell/H)) := (recover_smaller_scale hell hp).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((exp₂_mono (neg_le_neg he)).trans_eq (exp₂_neg_nat _)) hell.le
  change 8*H ≤ r/16*dyadic j
  calc
    _ ≤ 8*(ell*dyadic (j+m)) := by gcongr
    _ = 8*ell*dyadic m*dyadic j := by unfold dyadic; rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hm (dyadic_pos j).le

variable {B : Sequence Ω}
def Excluded (B : Sequence Ω) (idx : ℕ → ℕ)
    (R : ∀ j, IntrinsicOneHostReplacement (B.realization (idx j)).mesh) : Prop :=
  let M := fun j => (B.realization (idx j)).mesh
  let T := fun j => ((M j).T (R j).host).cell
  ∃ (c : E d) (r : ℝ) (p : ℕ → E d), 0 < r ∧ closedBall c r ⊆ (Ω : Set (E d)) ∧
    (∀ j, CleanHost (M j) (closedBall c r) (R j).host ∧ p j ∈ T j ∧
      8*(M j).maxDiameter ≤ rad r j ∧
      volume.real (blocked r p j) ≤ volume.real (closedBall c (r/2))/4) ∧
    ∀ i j, i < j → rad r i < dist (p j) (p i) ∧
      closedBall (p i) (2*(M i).maxDiameter) ⊆ blocked r p j ∧
      (∀ x ∈ T i, closedBall x (2*(M j).maxDiameter) ⊆ blocked r p j) ∧
      (∀ x ∈ T i, ∀ y ∈ T j, 2*(M j).maxDiameter < dist x y)

end RitzPk.AffineInterior.Balls
end
