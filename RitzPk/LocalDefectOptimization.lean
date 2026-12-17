import RitzPk.LocalDefectSummation
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Optimize the free smoothing scale simultaneously on all selected cells.
The gradient error may be exactly zero. In that case a limit of positive
smoothing radii is used. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LocalDefect
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open Completion Completion.CoordinateNecessity Completion.InverseNeighbor
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The normalized scale is the smaller of one and the positive
`(d+2)`-nd root. The first pair of inequalities controls the nodal
oscillation and the second pair controls the squared gradient cost. -/
theorem choose_scale (d : ℕ) {q : ℝ} (hq : 0 < q) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ^2 ≤ q^(2/((d:ℝ)+2)) ∧
      q/τ^d ≤ q^(2/((d:ℝ)+2)) + q ∧ τ^4 ≤ q^(4/((d:ℝ)+2)) ∧
      q^2/(τ^d)^2 ≤ q^(4/((d:ℝ)+2)) + q^2 := by
  rcases le_total q 1 with h | h
  · let τ := q^(1/((d:ℝ)+2))
    have ht : 0 < τ := Real.rpow_pos_of_pos hq _
    have he (n : ℕ) : τ^n = q^((n:ℝ)/((d:ℝ)+2)) := by
      unfold τ
      rw [← Real.rpow_mul_natCast hq.le]
      congr 1
      ring
    have he₂ : τ^2 = q^(2/((d:ℝ)+2)) := by simpa using he 2
    have he₄ : τ^4 = q^(4/((d:ℝ)+2)) := by simpa using he 4
    have heq : τ^2 * τ^d = q := by
      rw [mul_comm,← pow_add,he,Nat.cast_add,Nat.cast_ofNat,div_self (by positivity),
        Real.rpow_one]
    have hdiv : q/τ^d = τ^2 := (div_eq_iff (by positivity)).mpr heq.symm
    refine ⟨τ,ht,Real.rpow_le_one hq.le h (by positivity),he₂.le,?_,he₄.le,?_⟩
    · rw [hdiv,he₂]
      exact le_add_of_nonneg_right hq.le
    · rw [← div_pow,hdiv,show (τ^2)^2 = τ^4 by ring,he₄]
      exact le_add_of_nonneg_right (sq_nonneg _)
  · refine ⟨1,zero_lt_one,le_rfl,?_,?_,?_,?_⟩
    · rw [one_pow]
      exact Real.one_le_rpow h (by positivity)
    · rw [one_pow,div_one]
      exact le_add_of_nonneg_left (by positivity)
    · rw [one_pow]
      exact Real.one_le_rpow h (by positivity)
    · rw [one_pow,one_pow,div_one]
      exact le_add_of_nonneg_left (by positivity)

/-- Optimize a free-scale bound directly on nonnegative extended costs. -/
theorem optimize_cost {W : ℝ≥0∞} {A B η : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (h : ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      W ≤ ENNReal.ofReal (A*τ^4 + B*(η^2/(τ^d)^2))) :
    W ≤ ENNReal.ofReal ((A+B)*(η^(4/((d:ℝ)+2)) + η^2)) := by
  rcases eq_or_lt_of_le hη with hzero | hpos
  · subst η
    rw [Real.zero_rpow (by positivity : (4/((d:ℝ)+2)) ≠ 0),zero_pow (by decide : 2 ≠ 0),
      zero_add,mul_zero,ENNReal.ofReal_zero]
    have ht : Tendsto (fun τ : ℝ => ENNReal.ofReal (A*τ^4)) (𝓝[>] 0) (𝓝 0) := by
      have hi : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_pow (by decide : 4 ≠ 0),mul_zero,ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((hi.pow 4).const_mul A)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with τ hτ hτ1
    simpa only [zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,add_zero] using h τ hτ hτ1.le
  · obtain ⟨τ,hτ,hτ1,_,_,hfirst,hsecond⟩ := choose_scale d hpos
    apply (h τ hτ hτ1).trans
    apply ENNReal.ofReal_mono
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (hfirst.trans (le_add_of_nonneg_right (sq_nonneg η))) hA)
      (mul_le_mul_of_nonneg_left hsecond hB)

/-- The joint physical gradient error of the cutoff coordinates. The input
functions are members of the actual mapped space of the specified mesh. -/
def gradientError (M : MappedMesh Ω) (k : ℕ) (φ : Fin d → TestFunction Ω ℝ ⊤)
    (u : Fin d → (M.pkStage k).V) : ℝ :=
  Real.sqrt (∑ a : Fin d, ‖H01_gradient Ω
    (H01_test Ω (φ a)-(show H01 Ω from (u a).val))‖^2)

theorem gradientError_sq (M : MappedMesh Ω) (k : ℕ) (φ : Fin d → TestFunction Ω ℝ ⊤)
    (u : Fin d → (M.pkStage k).V) :
    gradientError M k φ u ^ 2 =
      ∑ a : Fin d, ‖H01_gradient Ω (H01_test Ω (φ a)-(show H01 Ω from (u a).val))‖^2 :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- Reassemble the measured cell estimate and optimize in terms of the
actual coordinate error. Neither the smoothing parameter nor a competitor
enters the two structural constants. -/
theorem sum_optimized (M : MappedMesh Ω) (k : ℕ) (φ : Fin d → TestFunction Ω ℝ ⊤)
    (u : Fin d → (M.pkStage k).V) {W : ℝ≥0∞} {C N : ℝ} (hC : 1 ≤ C) (hN : 1 ≤ N)
    {U : Set (E d)} (hU : IsCompact U)
    (h : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → W ≤
        ENNReal.ofReal ((d:ℝ)^2*(C*τ^4))*volume U +
        ENNReal.ofReal ((d:ℝ)*(C/(τ^d)^2*N))*
          ∑ a : Fin d, ENNReal.ofReal (‖H01_gradient Ω
            (H01_test Ω (φ a)-(show H01 Ω from (u a).val))‖^2))
    {η : ℝ} (hη : gradientError M k φ u ≤ η) :
    W ≤ ENNReal.ofReal (((d:ℝ)^2*C*volume.real U+(d:ℝ)*C*N)*
      (η^(4/((d:ℝ)+2)) + η^2)) := by
  have hC0 := zero_le_one.trans hC
  have hN0 := zero_le_one.trans hN
  have hV : 0 ≤ volume.real U := ENNReal.toReal_nonneg
  have hg : 0 ≤ gradientError M k φ u := Real.sqrt_nonneg _
  have hη0 := hg.trans hη
  have hvol : volume U = ENNReal.ofReal (volume.real U) :=
    (ENNReal.ofReal_toReal hU.measure_lt_top.ne).symm
  apply optimize_cost (d := d) (by positivity) (by positivity) hη0
  intro τ hτ hτ1
  have hsum : (∑ a : Fin d, ENNReal.ofReal (‖H01_gradient Ω
      (H01_test Ω (φ a)-(show H01 Ω from (u a).val))‖^2)) ≤ ENNReal.ofReal (η^2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),← gradientError_sq]
    exact ENNReal.ofReal_mono (pow_le_pow_left₀ hg hη 2)
  apply (h τ hτ hτ1).trans
  apply (add_le_add le_rfl (mul_le_mul_right hsum _)).trans
  rw [hvol,← ENNReal.ofReal_mul (by positivity : 0 ≤ (d:ℝ)^2*(C*τ^4)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (d:ℝ)*(C/(τ^d)^2*N)),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end RitzPk.LocalDefect
