import RitzPk.Completion.Core.ExactBestErrorSelection

/-!
# Surplus certification for contracting error schedules

The prescribed rate has to contract, not the realized best error. This
distinction is needed for irregular best-error schedules. In particular
the argument does not compare the surplus tail with an arbitrary
best-with-safety sequence.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology BigOperators

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem holder_height_scale (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1) :
    (∀ m, (heightScale m)^2 ≤ (heightScale m)^(1+α)) ∧
    (∀ m, (heightScale (m+1))^(1+α) ≤ (heightScale m)^(1+α)/2) := by
  constructor
  · intro m
    have hp := heightScale_pos m
    have h1 : heightScale m ≤ 1 := by
      unfold heightScale
      exact pow_le_one₀ (by norm_num) (by norm_num)
    have he : heightScale m ≤ (heightScale m)^α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' hp.le h1 hα.le hα1
    rw [sq,Real.rpow_add hp,Real.rpow_one]
    exact mul_le_mul_of_nonneg_left he hp.le
  · intro m
    have hp := heightScale_pos m
    have hp' := heightScale_pos (m+1)
    have hstep : heightScale (m+1) ≤ heightScale m := by
      rw [heightScale_succ]
      linarith
    rw [Real.rpow_add hp',Real.rpow_one,Real.rpow_add hp,Real.rpow_one]
    calc
      _ ≤ heightScale (m+1)*(heightScale m)^α :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp'.le hstep hα.le) hp'.le
      _ = _ := by rw [heightScale_succ]; ring

/-- The C¹ schedule also contracts without concavity of the modulus. -/
theorem modulus_height_scale (ω : ℝ → ℝ) (hmono : Monotone ω)
    (hlo : ∀ t : ℝ, 0 < t → t ≤ ω t) :
    (∀ m, (heightScale m)^2 ≤ heightScale m*ω (heightScale m)) ∧
    (∀ m, heightScale (m+1)*ω (heightScale (m+1)) ≤ heightScale m*ω (heightScale m)/2) := by
  constructor
  · intro m
    rw [sq]
    exact mul_le_mul_of_nonneg_left (hlo _ (heightScale_pos m)) (heightScale_pos m).le
  · intro m
    have hstep : heightScale (m+1) ≤ heightScale m := by
      rw [heightScale_succ]
      linarith [heightScale_pos m]
    calc
      _ ≤ heightScale (m+1)*ω (heightScale m) :=
        mul_le_mul_of_nonneg_left (hmono hstep) (heightScale_pos _).le
      _ = _ := by rw [heightScale_succ]; ring

namespace SurfaceP1Hierarchy

/-- The factor 6 comes from two interpolation errors, the ratio 1/2
and the sum of a geometric series. The safety square costs one more. -/
theorem surplusTail_rate (Q : SurfaceP1Hierarchy D)
    (hD : Bornology.IsBounded (D : Set (E d))) (hne : (D : Set (E d)).Nonempty)
    (hd : 0 < d) (b : E d → ℝ) (hb : ContinuousOn b (frontier (D : Set (E d))))
    (e : ℕ → ℝ) (he : ∀ m, (heightScale m)^2 ≤ e m) (hc : ∀ m, e (m+1) ≤ e m/2)
    (K : ℝ) (hK : 0 < K) (hbnd : ∀ m, Q.bestError b m ≤ K*e m) :
    ∃ A : ℝ, 0 < A ∧ ∀ m, Q.surplusTail b m + (heightScale m)^2 ≤ A*e m := by
  have hi (j : ℕ) : Q.interpolationError b j ≤ 2*(K*e j) :=
    (Q.best_error_comparison hD hne hd b hb j).2.2.trans
      (mul_le_mul_of_nonneg_left (hbnd j) (by norm_num))
  have hs (j : ℕ) : Q.surplus b j ≤ 3*K*e j := by
    calc
      _ ≤ 2*(K*e j)+2*(K*e (j+1)) :=
        (Q.surplus_le_errors hD b hb j).trans (add_le_add (hi j) (hi (j+1)))
      _ ≤ 2*(K*e j)+2*(K*(e j/2)) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc j) hK.le) (by norm_num))
      _ = _ := by ring
  refine ⟨6*K+1,by positivity,?_⟩
  intro m
  have hgeom (r : ℕ) : e (m+r) ≤ e m*(1/2 : ℝ)^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show m+r.succ = m+r+1 by omega,pow_succ]
      linarith [hc (m+r)]
  have hbound (r : ℕ) : Q.surplus b (m+r) ≤ (3*K*e m)*(1/2 : ℝ)^r := by
    calc
      _ ≤ 3*K*e (m+r) := hs _
      _ ≤ 3*K*(e m*(1/2 : ℝ)^r) :=
        mul_le_mul_of_nonneg_left (hgeom r) (by positivity)
      _ = _ := by ring
  have hsumm := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)).mul_left (3*K*e m)
  have htail : Summable (fun r => Q.surplus b (m+r)) := by
    apply hsumm.summable.of_norm_bounded
    intro r
    simpa only [Real.norm_eq_abs,abs_of_nonneg (Q.surplus_nonneg b (m+r))] using hbound r
  have hle : Q.surplusTail b m ≤ (3*K*e m)*(1-(1/2 : ℝ))⁻¹ :=
    (Summable.tsum_le_tsum hbound htail hsumm.summable).trans_eq hsumm.tsum_eq
  rw [show (1-(1/2 : ℝ))⁻¹ = 2 by norm_num] at hle
  exact (add_le_add hle (he m)).trans_eq (by ring)

end SurfaceP1Hierarchy
end RitzPk.Completion.Geometry
