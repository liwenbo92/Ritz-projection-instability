import RitzMain.Realization.H01SmoothScalarComposition
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Data.Nat.Pairing

/-!
# A dense list of actual smooth H01 tests

The protected H01 space is the actual smooth-test closure in its L2
value/gradient graph. A countable dense list in that separable graph is
approximated by actual tests at each reciprocal accuracy. A standard
pairing enumeration combines the two countable indices. This gives the
literal smooth-test list required by every-member catalogue completions.
No density or approximation property of a mesh family is assumed.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Metric MeasureTheory Filter
open scoped Classical ENNReal Distributions Topology

variable {d : ℕ}

/-- The original H01 definition supplies actual smooth tests arbitrarily
close in the actual graph norm, even for irregular or empty open sets. -/
theorem exists_H01_smooth_test_close (Ω : TopologicalSpace.Opens (E d))
    (u : H01 Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : TestFunction Ω ℝ ⊤, ‖u-H01_test Ω φ‖ < ε := by
  obtain ⟨φ,hφ⟩ := (mem_H01_iff_test_sequence Ω (u : GraphL2 d)).mp u.property
  have ht := H01_test_tendsto_of_pair Ω φ u hφ
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.1 ht ε hε
  refine ⟨φ N,?_⟩
  simpa only [dist_eq_norm,norm_sub_rev] using hN N le_rfl

theorem exists_dense_smooth_tests (Ω : TopologicalSpace.Opens (E d)) :
    ∃ test : ℕ → TestFunction Ω ℝ ⊤,
      ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∃ j,
        ‖u-H01_test Ω (test j)‖ < ε := by
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  letI : SecondCountableTopology (FunctionL2 d) :=
    MeasureTheory.Lp.SecondCountableTopology
  letI : SecondCountableTopology (GradientL2 d) :=
    MeasureTheory.Lp.SecondCountableTopology
  letI : SecondCountableTopology (GraphL2 d) := by infer_instance
  letI : SecondCountableTopology (H01 Ω) := by infer_instance
  let v : ℕ → H01 Ω := TopologicalSpace.denseSeq (H01 Ω)
  have hv : DenseRange v := TopologicalSpace.denseRange_denseSeq (H01 Ω)
  choose φ hφ using fun p : ℕ × ℕ =>
    exists_H01_smooth_test_close Ω (v p.1)
      (by positivity : 0 < (1/(p.2+1 : ℝ)))
  let test : ℕ → TestFunction Ω ℝ ⊤ := fun j => φ (Nat.unpair j)
  refine ⟨test,?_⟩
  intro u ε hε
  obtain ⟨n,hn⟩ := hv.exists_dist_lt u (half_pos hε)
  have hn' : ‖u-v n‖ < ε/2 := by simpa only [dist_eq_norm] using! hn
  obtain ⟨m,hm⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (half_pos hε))).exists
  refine ⟨Nat.pair n m,?_⟩
  have hnear := hφ (n,m)
  have htri : ‖u-H01_test Ω (φ (n,m))‖ ≤
      ‖u-v n‖+‖v n-H01_test Ω (φ (n,m))‖ := by
    calc
      _ = ‖(u-v n)+(v n-H01_test Ω (φ (n,m)))‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have hfinal : ‖u-H01_test Ω (φ (n,m))‖ < ε := by
    exact htri.trans_lt (by linarith)
  simpa only [test,Nat.unpair_pair] using hfinal

end RitzPk.Completion
