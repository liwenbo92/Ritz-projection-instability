import RitzPk.FixedV5Support
import Mathlib.Analysis.Calculus.SmoothSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Completion.Inputs
open scoped Classical ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

variable {a : ℕ → ℝ} {f : ℕ → E d → ℝ}

theorem support_boundary (ha : ∀ i, 0 < a i)
    (hs : ∀ x, Summable (fun i => a i * f i x))
    (hp : ∀ i x, 0 ≤ f i x) (hn : ∀ i, ∃ x, 0 < f i x)
    (hi : ∀ i, tsupport (f i) ⊆ (Ω : Set (E d)))
    (ht : Shrinks f) (ho : (0 : E d) ∈ frontier (Ω : Set (E d))) :
    (∀ x, 0 ≤ ∑' i, a i * f i x) ∧
    tsupport (fun y => ∑' i, a i * f i y) ∩ frontier (Ω : Set (E d)) = {0} := by
  have hn' (x : E d) (i : ℕ) := mul_nonneg (ha i).le (hp i x)
  refine ⟨fun x => tsum_nonneg (hn' x),Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨?_,ho⟩)⟩
  · intro x hx
    rcases inside_or_zero hi ht a hx.1 with h|h
    · exact h
    · exact (hx.2.2 (Ω.isOpen.interior_eq.symm ▸ h)).elim
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨i,h⟩ := (ht ε hε).exists
    obtain ⟨x,hx⟩ := hn i
    refine ⟨x,?_,by rw [dist_zero_left]; exact h x hx.ne'⟩
    exact (lt_of_lt_of_le (mul_pos (ha i) hx)
      ((hs x).le_tsum i (fun j _ => hn' x j))).ne'

end RitzPk.CornerV5
