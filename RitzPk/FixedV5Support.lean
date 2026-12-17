import RitzPk.CornerV5Fixed
import Mathlib.Analysis.Calculus.SmoothSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Completion.Inputs
open scoped Classical ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

variable {a : ℕ → ℝ} {f : ℕ → E d → ℝ}

def Shrinks (f : ℕ → E d → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, f i x ≠ 0 → ‖x‖ < ε

theorem local_sum (ht : Shrinks f) (a : ℕ → ℝ) {x : E d} (hx : x ≠ 0) :
    ∃ s : Finset ℕ, (fun y => ∑' i, a i * f i y) =ᶠ[𝓝 x]
      (fun y => ∑ i ∈ s, a i * f i y) := by
  have hp := norm_pos_iff.mpr hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht _ (half_pos hp))
  refine ⟨Finset.range N,?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually
    (lt_mem_nhds (show ‖x‖/2 < ‖x‖ by linarith))] with y hy
  apply tsum_eq_sum
  intro i hi
  have hz : f i y = 0 := by
    by_contra h
    exact (hN i (le_of_not_gt (mt Finset.mem_range.mpr hi)) y h).not_ge (le_of_lt hy)
  exact mul_eq_zero_of_right _ hz

theorem away (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (ht : Shrinks f) (a : ℕ → ℝ) {x : E d} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => ∑' i, a i * f i y) x := by
  obtain ⟨s,hs⟩ := local_sum ht a hx
  exact (ContDiff.sum (s:=s) (f:=fun i y => a i * f i y)
    (fun i _ => contDiff_const.mul (hf i))).contDiffAt.congr_of_eventuallyEq hs

theorem inside_or_zero (hi : ∀ i, tsupport (f i) ⊆ (Ω : Set (E d)))
    (ht : Shrinks f) (a : ℕ → ℝ) :
    tsupport (fun y => ∑' i, a i * f i y) ⊆ insert 0 (Ω : Set (E d)) := by
  intro x hx
  by_cases hz : x = 0
  · exact Or.inl hz
  right
  by_contra hout
  obtain ⟨s,hs⟩ := local_sum ht a hz
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, f i y = 0 :=
    (eventually_all_finset _).mpr fun i _ =>
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hout (hi i h))
  filter_upwards [he,hs] with y hy h
  exact h.trans (Finset.sum_eq_zero (fun i h' => mul_eq_zero_of_right _ (hy i h')))

end RitzPk.CornerV5
