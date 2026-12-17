import RitzPk.Completion.Planar.BellmanModes
import RitzPk.Completion.Planar.StateCoefficientModel
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bellman integration on the complete original trajectory class

Every derivative and limit is obtained from the literal finite F,q,c,H
coefficient representation.  No topology on the infinite function type
is substituted for that representation.  The lower bound applies to
every original `FullTrajectory`; the equality theorem requires a null
trajectory and does not assert that such trajectories have been built.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ}

/-- Finite-dimensional bilinear differentiation in the exact original
coefficient coordinates.  No normed-space instance on the state type is
needed.  The two paths and velocities may be different. -/
theorem stateAction_hasDerivAt (A : RealAction (PlanarState k alpha))
    (x y : ℝ → PlanarState k alpha) (v w : PlanarState k alpha) (s : ℝ)
    (hx : ∀ block a, HasDerivAt (fun t => stateCoefficient (x t) block a)
      (stateCoefficient v block a) s)
    (hy : ∀ block a, HasDerivAt (fun t => stateCoefficient (y t) block a)
      (stateCoefficient w block a) s) :
    HasDerivAt (fun t => A (x t) (y t)) (A v (y s)+A (x s) w) s := by
  have he : (fun t => A (x t) (y t)) = fun t =>
      ∑ i : StateCoefficientIndex k, ∑ j : StateCoefficientIndex k,
        stateCoefficient (x t) i.1 i.2 * stateCoefficient (y t) j.1 j.2 *
          A (stateCoefficientGenerator k alpha i) (stateCoefficientGenerator k alpha j) := by
    funext t
    exact stateAction_expand A (x t) (y t)
  rw [he,stateAction_expand A v (y s),stateAction_expand A (x s) w]
  have h (i j : StateCoefficientIndex k) :=
    ((hx i.1 i.2).mul (hy j.1 j.2)).mul_const
      (A (stateCoefficientGenerator k alpha i) (stateCoefficientGenerator k alpha j))
  simp only [← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i hi
  apply HasDerivAt.fun_sum
  intro j hj
  convert h i j using 1 <;> first | rfl | ring

/-- Joint scalar continuity follows from all finite coefficients, even
when the state and velocity maps were not assigned an ambient topology. -/
theorem stateAction_continuousOn (A : RealAction (PlanarState k alpha))
    (x y : ℝ → PlanarState k alpha) (S : Set ℝ)
    (hx : ∀ block a, ContinuousOn (fun t => stateCoefficient (x t) block a) S)
    (hy : ∀ block a, ContinuousOn (fun t => stateCoefficient (y t) block a) S) :
    ContinuousOn (fun t => A (x t) (y t)) S := by
  have he : (fun t => A (x t) (y t)) = fun t =>
      ∑ i : StateCoefficientIndex k, ∑ j : StateCoefficientIndex k,
        stateCoefficient (x t) i.1 i.2 * stateCoefficient (y t) j.1 j.2 *
          A (stateCoefficientGenerator k alpha i) (stateCoefficientGenerator k alpha j) := by
    funext t
    exact stateAction_expand A (x t) (y t)
  rw [he]
  apply continuousOn_finsetSum
  intro i hi
  apply continuousOn_finsetSum
  intro j hj
  exact ((hx i.1 i.2).mul (hy j.1 j.2)).mul continuousOn_const

theorem stateAction_tendsto_zero (A : RealAction (PlanarState k alpha))
    (x y : ℝ → PlanarState k alpha)
    (hx : ∀ block a, Tendsto (fun t => stateCoefficient (x t) block a) atTop (𝓝 0))
    (hy : ∀ block a, Tendsto (fun t => stateCoefficient (y t) block a) atTop (𝓝 0)) :
    Tendsto (fun t => A (x t) (y t)) atTop (𝓝 0) := by
  have h (i j : StateCoefficientIndex k) :
      Tendsto (fun t => stateCoefficient (x t) i.1 i.2 * stateCoefficient (y t) j.1 j.2 *
        A (stateCoefficientGenerator k alpha i) (stateCoefficientGenerator k alpha j))
        atTop (𝓝 0) := by
    simpa only [zero_mul] using ((hx i.1 i.2).mul (hy j.1 j.2)).mul_const
      (A (stateCoefficientGenerator k alpha i) (stateCoefficientGenerator k alpha j))
  have hsum := tendsto_finsetSum Finset.univ (fun i _ =>
    tendsto_finsetSum Finset.univ (fun j _ => h i j))
  simpa only [← stateAction_expand,Finset.sum_const_zero] using hsum

namespace FullTrajectory
variable (hk : 0 < k) (T : FullTrajectory (alpha := alpha) hk)

/-- The state coefficient bound follows from the original simultaneous
state/velocity exponential envelope.  The square-root passage retains
the factor two in its exponent. -/
theorem coefficient_exponential : ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ s, 0 ≤ s → ∀ block a,
      |stateCoefficient (T.state s) block a| ≤ C*Real.exp (-c*s) := by
  obtain ⟨C,c,hC,hc,hbound⟩ := T.exponential
  refine ⟨C,c,hC,hc,?_⟩
  intro s hs block a
  apply abs_le_of_sq_le_sq _ (mul_nonneg hC.le (Real.exp_pos _).le)
  have he : (C*Real.exp (-c*s))^2=C^2*Real.exp (-2*c*s) := by
    rw [mul_pow,pow_two (Real.exp (-c*s)),← Real.exp_add]
    congr 2
    ring
  rw [he]
  exact (stateCoefficient_square_le (T.state s) block a).trans
    ((le_add_of_nonneg_right (stateSq_nonneg (T.velocity s))).trans (hbound s hs))

theorem coefficient_tendsto_zero (block : Fin 4) (a : Exponent 1 k) :
    Tendsto (fun s => stateCoefficient (T.state s) block a) atTop (𝓝 0) := by
  obtain ⟨C,c,hC,hc,hbound⟩ := T.coefficient_exponential hk
  have hexp : Tendsto (fun s => C*Real.exp (-c*s)) atTop (𝓝 0) := by
    simpa only [RitzPk.Strip.decMode,mul_zero] using
      (RitzPk.Strip.decMode_tendsto_zero c hc).const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · exact Eventually.of_forall (fun s => norm_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simpa only [Real.norm_eq_abs] using hbound s hs block a

theorem storage_hasDerivAt (P : RealAction (PlanarState k alpha))
    (hP : actionSymmetric P) (s : ℝ) (hs : 0 ≤ s) :
    HasDerivAt (fun t => P (T.state t) (T.state t))
      (2*P (T.state s) (T.velocity s)) s := by
  have h := stateAction_hasDerivAt P T.state T.state (T.velocity s) (T.velocity s) s
    (T.derivative s hs) (T.derivative s hs)
  convert h using 1
  rw [hP (T.velocity s) (T.state s)]
  ring

theorem storage_tendsto_zero (P : RealAction (PlanarState k alpha)) :
    Tendsto (fun s => P (T.state s) (T.state s)) atTop (𝓝 0) :=
  stateAction_tendsto_zero P T.state T.state (T.coefficient_tendsto_zero hk)
    (T.coefficient_tendsto_zero hk)

/-- The improper cost is the limit of actual finite-time costs, using
the integrability already required in the original trajectory record. -/
theorem finite_cost_tendsto : Tendsto
    (fun t => ∫ s in (0:ℝ)..t, runningCost hk (T.state s) (T.velocity s))
    atTop (𝓝 (T.cost hk)) := by
  have h := intervalIntegral_tendsto_integral_Ioi (0:ℝ)
    (T.integrable.mono_set Ioi_subset_Ici_self)
    (tendsto_id : Tendsto (fun t : ℝ => t) atTop atTop)
  simpa only [FullTrajectory.cost,integral_Ici_eq_integral_Ioi] using! h

/-- If an actual original trajectory lies in the complete residual
kernel at every nonnegative time, its cost is exactly its initial
storage.  This theorem constructs neither that trajectory nor its
exponential bound. -/
theorem cost_eq_storage_of_null (P : RealAction (PlanarState k alpha))
    (hP : actionSymmetric P)
    (hnull : ∀ s, 0 ≤ s → runningCost hk (T.state s) (T.velocity s)+
      2*P (T.state s) (T.velocity s)=0) :
    T.cost hk=P (T.state 0) (T.state 0) := by
  have hd (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivAt (fun t => -P (T.state t) (T.state t))
        (runningCost hk (T.state s) (T.velocity s)) s := by
    rw [add_eq_zero_iff_eq_neg.mp (hnull s hs)]
    exact (T.storage_hasDerivAt hk P hP s hs).neg
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (T.integrable.mono_set Ioi_subset_Ici_self)
    (by simpa only [neg_zero] using (T.storage_tendsto_zero hk P).neg)
  simpa only [FullTrajectory.cost,integral_Ici_eq_integral_Ioi,zero_sub,neg_neg] using h

end FullTrajectory

namespace AttainedBellmanEquation
variable (hk : 0 < k) (E : AttainedBellmanEquation (alpha := alpha) hk)

/-- The lower value bound is a consequence of the original full Bellman
residual and the specified complete exponential trajectory class.  It
does not require constructing the null flow first. -/
theorem trajectory_lower_bound (T : FullTrajectory (alpha := alpha) hk) :
    E.P (T.state 0) (T.state 0) ≤ T.cost hk := by
  have hfinite (t : ℝ) (ht : 0 ≤ t) :
      E.P (T.state 0) (T.state 0)-E.P (T.state t) (T.state t) ≤
        ∫ s in (0:ℝ)..t, runningCost hk (T.state s) (T.velocity s) := by
    have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht
      (g := fun s => -E.P (T.state s) (T.state s))
      (g' := fun s => -(2*E.P (T.state s) (T.velocity s)))
      (φ := fun s => runningCost hk (T.state s) (T.velocity s))
      (by
        intro s hs
        exact (T.storage_hasDerivAt hk E.P E.symmetric s hs.1).neg.continuousAt.continuousWithinAt)
      (by
        intro s hs
        exact (T.storage_hasDerivAt hk E.P E.symmetric s hs.1.le).neg.hasDerivWithinAt)
      (T.integrable.mono_set (fun s hs => hs.1))
      (by
        intro s hs
        have h := E.residual_nonnegative (T.state s) (T.velocity s) (T.legal s hs.1.le)
        linarith)
    simpa only [neg_sub_neg] using h
  apply le_of_tendsto_of_tendsto
    (f := fun t => E.P (T.state 0) (T.state 0)-E.P (T.state t) (T.state t))
    (g := fun t => ∫ s in (0:ℝ)..t, runningCost hk (T.state s) (T.velocity s))
    (by simpa only [sub_zero] using tendsto_const_nhds.sub (T.storage_tendsto_zero hk E.P))
    (T.finite_cost_tendsto hk)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hfinite t ht

/-- Assembly after an actual full null-flow producer.  The premise is
explicit and this conditional constructor does not close the original
physical stable-value existence theorem.  Its lower-bound field is
already proved for every original trajectory above. -/
def valueOfNullTrajectories
    (paths : ∀ x : PlanarState k alpha,
      {T : FullTrajectory (alpha := alpha) hk // T.state 0=x ∧
        ∀ s, 0 ≤ s → T.velocity s=E.feedback hk (T.state s)}) :
    FullBellmanValue (alpha := alpha) hk where
  toAttainedBellmanEquation := E
  attained_path x := by
    let T := (paths x).val
    refine ⟨T,(paths x).property.1,?_⟩
    have hnull (s : ℝ) (hs : 0 ≤ s) :
        runningCost hk (T.state s) (T.velocity s)+2*E.P (T.state s) (T.velocity s)=0 := by
      rw [(paths x).property.2 s hs]
      exact E.feedback_null hk (T.state s)
    have hcost := T.cost_eq_storage_of_null hk E.P E.symmetric hnull
    rw [hcost,(paths x).property.1]
  lower_bound := E.trajectory_lower_bound hk

end AttainedBellmanEquation
end RitzPk.Completion.Planar
