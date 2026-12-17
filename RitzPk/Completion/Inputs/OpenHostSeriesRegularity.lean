import RitzPk.Completion.Inputs.OpenHostSeriesBase

/-!
# The actual representative of an open-host source series

Finite coefficient superlevels give continuity at the unique accumulation
point without sorting the heterogeneous catalogue. Smoothness off that
point comes from the actual locally finite source list. Exact unit
normalization is attained by a selected coefficient-one profile.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal Distributions Topology BigOperators
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Order-free vanishing suitable for an arbitrary enumeration of retained
rows and depths. It makes no statement about finite-element degree. -/
def FiniteCoefficientSuperlevels (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → {j : ℕ | ε ≤ |a j|}.Finite

namespace OpenHostSources
variable (F : OpenHostSources Ω)

theorem value_smooth_off (a : ℕ → ℝ) (x : E d) (hx : x ≠ F.accumulation) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (F.value a) x := by
  classical
  obtain ⟨U, hU, hxU, hfinite⟩ := F.locallyFiniteOff x hx
  let s : Finset ℕ := hfinite.toFinset
  have hlocal (y : E d) (hy : y ∈ U) :
      F.value a y = ∑ j ∈ s, a j * F.source j y := by
    by_cases h : ∃ j, F.source j y ≠ 0
    · obtain ⟨j, hj⟩ := h
      have hjs : j ∈ s := hfinite.mem_toFinset.mpr ⟨y, hy, hj⟩
      rw [F.value_at_nonzero a y j hj]
      symm
      apply Finset.sum_eq_single j
      · intro i hi hij
        rw [F.source_zero_of_other y j hj i hij, mul_zero]
      · intro hjnot
        exact (hjnot hjs).elim
    · have hz : ∀ j, F.source j y = 0 := by simpa using h
      simp [F.value_at_zero a y hz, hz]
  have hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : E d => ∑ j ∈ s, a j * F.source j y) := by
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : E d => (0 : ℝ)))
    | @insert j s hj ih =>
      have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : E d => a j * F.source j y) :=
        contDiff_const.mul (F.source j).contDiff
      simpa only [Finset.sum_insert hj] using hc.add ih
  apply hsmooth.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hxU] with y hy
  exact hlocal y hy

/-- No order of the catalogue is used: split off the finite coefficient
superlevel and estimate the unique possible active profile outside it. -/
theorem value_continuous (a : ℕ → ℝ) (ha : FiniteCoefficientSuperlevels a) :
    Continuous (F.value a) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x F.accumulation with rfl | hx
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    let s : Finset ℕ := (ha ε hε).toFinset
    let g : E d → ℝ := fun y => ∑ j ∈ s, |a j * F.source j y|
    have hfinite : ∀ t : Finset ℕ,
        Continuous (fun y : E d => ∑ j ∈ t, |a j * F.source j y|) := by
      intro t
      induction t using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : E d => (0 : ℝ)))
      | @insert j t hj ih =>
        have hc : Continuous (fun y : E d => |a j * F.source j y|) :=
          (continuous_const.mul (F.source j).contDiff.continuous).abs
        simpa only [Finset.sum_insert hj] using! hc.add ih
    have hg : Continuous g := hfinite s
    have hgp : g F.accumulation = 0 := by simp [g, F.atAccumulation]
    have ht : Tendsto g (𝓝 F.accumulation) (𝓝 (0 : ℝ)) := by
      rw [← hgp]
      exact hg.continuousAt
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with y hy
    rw [F.value_at_accumulation a, Real.dist_eq, sub_zero]
    by_cases h : ∃ j, F.source j y ≠ 0
    · obtain ⟨j, hj⟩ := h
      rw [F.value_at_nonzero a y j hj]
      by_cases hjs : j ∈ s
      · exact (Finset.single_le_sum (fun i hi => abs_nonneg (a i * F.source i y))
          hjs).trans_lt hy
      · have hsmall : |a j| < ε := by
          apply lt_of_not_ge
          intro hlarge
          exact hjs ((ha ε hε).mem_toFinset.mpr hlarge)
        calc
          |a j * F.source j y| = |a j| * F.source j y := by
            rw [abs_mul, source_apply, abs_of_nonneg (F.range j y).1]
          _ ≤ |a j| * 1 :=
            mul_le_mul_of_nonneg_left (F.range j y).2 (abs_nonneg _)
          _ < ε := by simpa only [mul_one] using hsmall
    · have hz : ∀ j, F.source j y = 0 := by simpa using h
      simpa [F.value_at_zero a y hz] using hε
  · exact (F.value_smooth_off a x hx).continuousAt

/-- Essential unit norm follows from the same coefficient-one smooth
profile and its positive-measure near-peak sets, not from a point alone. -/
theorem input_unit (a : ℕ → ℝ)
    (hs : Summable (fun j => a j • H01_test Ω (F.source j)))
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (j₀ : ℕ) (hunit : a j₀ = 1) :
    physicalEssentialSup Ω (F.input a) = 1 := by
  unfold physicalEssentialSup
  rw [eLpNorm_congr_ae (ae_restrict_of_ae (F.input_value_ae a hs))]
  apply le_antisymm
  · rw [eLpNorm_exponent_top]
    simpa only [ENNReal.ofReal_one] using
      (eLpNormEssSup_le_of_ae_bound (f := F.value a)
        (μ := volume.restrict (Ω : Set (E d))) (C := (1 : ℝ))
        (Eventually.of_forall (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (F.value_range a ha x).1]
          exact (F.value_range a ha x).2)))
  · have hsource : eLpNorm (F.source j₀ : E d → ℝ) ∞
        (volume.restrict (Ω : Set (E d))) = 1 :=
      smooth_unit_essential Ω (F.source j₀)
        (fun x => by rw [source_apply, abs_of_nonneg (F.range j₀ x).1]; exact (F.range j₀ x).2)
        (by obtain ⟨x, hx⟩ := F.peak j₀; exact ⟨x, by rw [source_apply, hx, abs_one]⟩)
    rw [← hsource]
    apply eLpNorm_mono_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : F.source j₀ x = 0
    · rw [hx, norm_zero]
      exact norm_nonneg _
    · rw [F.value_at_nonzero a x j₀ hx, hunit, one_mul]

end OpenHostSources
end RitzPk.Completion.Inputs
