import RitzPk.PolyV5Compare
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Tactic
import RitzPk.PolyV5Reflection
import RitzPk.PolyV5Kernel
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

namespace Polygon
variable {ι : Type} (P : Polygon Ω ι) {h : ℝ}
local notation "K" => closure (Ω : Set V)

theorem far (i : ι) (hx : h ≤ P.gap i x) {y : V} (hy : y ∈ K) :
    h ≤ ‖P.mirror i x-y‖ := by
  have he := P.gap_le i y (P.mirror i x)
  rw [gap_mirror,norm_sub_rev] at he
  linarith [P.gap_nn i hy]

variable [Fintype ι]
def oddPart (f : V → ℝ) := f - ∑ i, f ∘ P.mirror i

theorem odd_smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (P.oddPart f) := by
  apply hf.sub
  rw [show (∑ i, f ∘ P.mirror i) = fun y => ∑ i, f (P.mirror i y) by ext; simp]
  exact ContDiff.sum fun i _ => hf.comp (P.mirror_smooth i)

theorem odd_lap (hf : ContDiff ℝ ∞ f) (x : V) :
    lap (P.oddPart f) x = P.oddPart (lap f) x := by
  have hs : ContDiff ℝ ∞ (∑ i, f ∘ P.mirror i) := by
    rw [show (∑ i, f ∘ P.mirror i) = fun y => ∑ i, f (P.mirror i y) by ext; simp]
    exact ContDiff.sum fun i _ => hf.comp (P.mirror_smooth i)
  rw [oddPart,lap_sub hf hs,lap_sum _ (fun i => hf.comp (P.mirror_smooth i))]
  simp only [oddPart,Pi.sub_apply,Finset.sum_apply,P.mirror_lap hf,Function.comp_apply]

theorem odd_zero (hx : x ∈ K) (ho : x ∉ Ω) (hg : P.Good h x)
    (hf : ∀ i, h ≤ P.gap i x → f (P.mirror i x) = 0) : P.oddPart f x = 0 := by
  obtain ⟨i,hi⟩ := P.active hx ho
  rw [oddPart,Pi.sub_apply,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [P.mirror_fixed i hi]
  · intro j _ hji
    apply hf j
    by_contra! he
    exact hji (hg j i he.le (by linarith [P.gap_nn j hx]))

def test (h : ℝ) (x : V) :=
  (fun y => rho h (x-y)) - ∑ i, (fun y => rho h (P.mirror i x-y))

theorem test_zero (hh : 0 < h) (hx : x ∈ K) (hg : P.Good h x)
    {y : V} (hy : y ∈ K) (ho : y ∉ Ω) : P.test h x y = 0 := by
  obtain ⟨i,hi⟩ := P.active hy ho
  rw [test,Pi.sub_apply,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · apply sub_eq_zero.mpr
    apply rho_radial
    have he := P.mirror_dist i x y
    rw [hi,mul_zero,add_zero] at he
    nlinarith [norm_nonneg (P.mirror i x-y),norm_nonneg (x-y)]
  intro j _ hji
  apply rho_zero hh
  by_cases hj : h ≤ P.gap j x
  · exact P.far j hj hy
  have he : h ≤ P.gap i x := le_of_not_gt fun he => hji (hg j i (le_of_not_ge hj) he.le)
  have hd := P.gap_le i x y
  rw [hi,sub_zero] at hd
  nlinarith [P.mirror_dist j x y,mul_nonneg (P.gap_nn j hx) (P.gap_nn j hy),
    norm_nonneg (P.mirror j x-y)]

theorem shifted_smooth (h : ℝ) (x : V) : ContDiff ℝ ∞ (fun y => rho h (x-y)) :=
  (rho_smooth h).comp (contDiff_const.sub contDiff_id)

theorem sum_smooth (h : ℝ) (x : V) :
    ContDiff ℝ ∞ (∑ i, (fun y => rho h (P.mirror i x-y))) := by
  rw [show (∑ i, (fun y => rho h (P.mirror i x-y))) =
    fun y => ∑ i, rho h (P.mirror i x-y) by ext; simp]
  exact ContDiff.sum fun _ _ => shifted_smooth _ _

theorem test_smooth (h : ℝ) (x : V) : ContDiff ℝ ∞ (P.test h x) :=
  (shifted_smooth h x).sub (P.sum_smooth h x)

theorem test_lap (h : ℝ) (x y : V) :
    lap (P.test h x) y = lap (rho h) (x-y) - ∑ i, lap (rho h) (P.mirror i x-y) := by
  rw [test,lap_sub (shifted_smooth h x) (P.sum_smooth h x),
    lap_sum _ (fun i => shifted_smooth h (P.mirror i x))]
  simp only [Pi.sub_apply,Finset.sum_apply,lap_flip (rho_smooth h)]

end Polygon

end RitzPk.PlanarV5.Regular
