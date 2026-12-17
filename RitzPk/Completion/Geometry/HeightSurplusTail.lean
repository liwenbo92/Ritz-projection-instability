import RitzPk.Completion.Geometry.HeightErrorRates
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology BigOperators

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}
namespace SurfaceP1Hierarchy
variable (Q : SurfaceP1Hierarchy D)

theorem surplus_summable_of_power_rate (b : E d → ℝ) (s : ℝ) (hs : 0 < s)
    (hrate : Q.PowerRate (Q.surplus b) s) : Summable (Q.surplus b) := by
  obtain ⟨C, hC, hbound⟩ := hrate
  have htheta : 0 ≤ (1/2 : ℝ)^s := (Real.rpow_pos_of_pos (by norm_num) s).le
  have htheta1 : (1/2 : ℝ)^s < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs
  apply ((hasSum_geometric_of_lt_one htheta htheta1).summable.mul_left C).of_norm_bounded
  intro m
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Q.surplus_nonneg b m),
    heightScale_power_geometric] using hbound m

theorem surplus_shift_summable (b : E d → ℝ) (hs : Summable (Q.surplus b)) (m : ℕ) :
    Summable (fun r => Q.surplus b (m+r)) :=
  hs.comp_injective (fun a b (h : m+a = m+b) => Nat.add_left_cancel h)

theorem surplusTail_nonneg (b : E d → ℝ) (m : ℕ) : 0 ≤ Q.surplusTail b m :=
  tsum_nonneg (fun r => Q.surplus_nonneg b (m+r))

theorem surplusTail_step (b : E d → ℝ) (hs : Summable (Q.surplus b)) (m : ℕ) :
    Q.surplusTail b m = Q.surplus b m+Q.surplusTail b (m+1) := by
  simpa only [surplusTail, Nat.add_zero, Nat.add_assoc, Nat.add_comm,
    Nat.add_left_comm] using (Q.surplus_shift_summable b hs m).tsum_eq_zero_add

theorem interpolationError_le_surplusTail
    (hD : Bornology.IsBounded (D : Set (E d)))
    (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d))))
    (hs : Summable (Q.surplus b)) (m : ℕ) :
    Q.interpolationError b m ≤ Q.surplusTail b m := by
  have hsum (N : ℕ) :
      (∑ r ∈ Finset.range N, Q.surplus b (m+r)) ≤ Q.surplusTail b m :=
    Summable.sum_le_tsum (Finset.range N) (fun r _ => Q.surplus_nonneg b (m+r))
      (Q.surplus_shift_summable b hs m)
  have hshift : Tendsto (fun N : ℕ => m+N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_add_left N m) tendsto_id
  have hlimit : Tendsto (fun N => Q.interpolationError b (m+N)+Q.surplusTail b m)
      atTop (𝓝 (Q.surplusTail b m)) := by
    simpa only [zero_add] using!
      ((Q.interpolationError_tendsto_zero b hb).comp hshift).add_const (Q.surplusTail b m)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlimit
    (Eventually.of_forall (fun N =>
      (Q.interpolationError_finite_tail hD b hb m N).trans
        (add_le_add le_rfl (hsum N))))

theorem surplusTail_controls (hD : Bornology.IsBounded (D : Set (E d)))
    (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d))))
    (hs : Summable (Q.surplus b)) (m : ℕ) :
    HeightError (frontier (D : Set (E d))) b (Q.nodal m b) (Q.surplusTail b m) := by
  intro x hx
  exact (Q.interpolationError_controls hD b hb m x hx).trans
    (Q.interpolationError_le_surplusTail hD b hb hs m)

/-- The actual inward height used by the surplus-tail construction. -/
def surplusShiftedHeight (b : E d → ℝ) (A : ℝ) (m : ℕ) (x : E d) : ℝ :=
  Q.nodal m b x-2*Q.surplusTail b m-A*(heightScale m)^2

theorem surplusShiftedHeight_gap (hD : Bornology.IsBounded (D : Set (E d)))
    (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d))))
    (hs : Summable (Q.surplus b)) (A : ℝ) (m : ℕ)
    (x : E d) (hx : x ∈ frontier (D : Set (E d))) :
    Q.surplusTail b m+A*(heightScale m)^2 ≤ b x-Q.surplusShiftedHeight b A m x ∧
      b x-Q.surplusShiftedHeight b A m x ≤ 3*Q.surplusTail b m+A*(heightScale m)^2 :=
  surplus_shift_gap _ _ _ _ _ (Q.surplusTail_controls hD b hb hs m x hx)

theorem surplusShiftedHeight_increment (hD : Bornology.IsBounded (D : Set (E d)))
    (b : E d → ℝ) (hs : Summable (Q.surplus b)) (A : ℝ) (m : ℕ)
    (x : E d) (hx : x ∈ frontier (D : Set (E d))) :
    Q.surplus b m+(3/4 : ℝ)*A*(heightScale m)^2 ≤
      Q.surplusShiftedHeight b A (m+1) x-Q.surplusShiftedHeight b A m x := by
  have hstep : |Q.nodal (m+1) b x-Q.nodal m b x| ≤ Q.surplus b m :=
    heightError_of_heightDistance (frontier_isCompact hD)
      (Q.affine (m+1) b).1 (Q.affine m b).1 x hx
  simpa only [surplusShiftedHeight, heightScale_succ] using
    surplus_shift_increment (Q.nodal m b x) (Q.nodal (m+1) b x)
      (Q.surplusTail b m) (Q.surplusTail b (m+1)) (Q.surplus b m)
      (heightScale m) A (Q.surplusTail_step b hs m) hstep

theorem surplusShiftedHeight_strict_step (hD : Bornology.IsBounded (D : Set (E d)))
    (b : E d → ℝ) (hs : Summable (Q.surplus b)) (A : ℝ) (hA : 0 < A) (m : ℕ)
    (x : E d) (hx : x ∈ frontier (D : Set (E d))) :
    Q.surplusShiftedHeight b A m x < Q.surplusShiftedHeight b A (m+1) x := by
  have h := Q.surplusShiftedHeight_increment hD b hs A m x hx
  have hterm : 0 < (3/4 : ℝ)*A*(heightScale m)^2 := by
    exact mul_pos (mul_pos (by norm_num) hA) (sq_pos_of_pos (heightScale_pos m))
  have hd := Q.surplus_nonneg b m
  linarith

end SurfaceP1Hierarchy
end RitzPk.Completion.Geometry
