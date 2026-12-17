import RitzPk.Completion.Public.TwinSelection
import RitzPk.Completion.Public.AffineCommonInput
import RitzPk.Completion.Public.PolynomialSharpDomains

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzPk.Completion.Inputs Set MeasureTheory Filter
open scoped Topology ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {k : ℕ}

/-- The ordinary bounded-input result deliberately has no continuity
field. Its chosen representative is smooth away from the unique point.
The sum, duals, and current stage are the actual supplied ones. -/
structure GluedInputResult (F : DisjointPhysicalFamily Ω k) (a : ℕ → ℝ)
    (hd : 2 ≤ d) where
  u : H01 Ω
  value : E d → ℝ
  u_eq_series : u = F.input a
  value_eq_series : value = F.value a
  representation : H01_value Ω u =ᵐ[volume] value
  nonnegative : ∀ x, 0 ≤ value x
  unit : physicalEssentialSup Ω u = 1
  compact : HasCompactSupport value
  support : tsupport value ⊆ F.common
  smoothOff : ∀ x, x ≠ F.accumulation → ContDiffAt ℝ (↑(⊤ : ℕ∞)) value x
  squaredEnergy : ‖H01_gradient Ω u‖ ^ 2 ≤
    F.CE ^ 2 * ∑' j : ℕ, (a j) ^ 2 * (1/4 : ℝ) ^ (j+1)
  normEnergy : ‖H01_gradient Ω u‖ ≤ F.CE / Real.sqrt 3
  stageFinite : ∀ j, physicalEssentialSup Ω
    ((F.stage j).ambientOperator Ω (F.inner j) hd u) ≠ ⊤
  stageGrowth : ∀ j, a j * (F.c * F.γ ^ (j+1)) / F.reaction ≤
    (physicalEssentialSup Ω ((F.stage j).ambientOperator Ω (F.inner j) hd u)).toReal

def glue_on_chosen_family (F : DisjointPhysicalFamily Ω k) (hd : 2 ≤ d)
    (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (j₀ : ℕ) (hunit : a j₀ = 1) :
    GluedInputResult F a hd where
  u := F.input a
  value := F.value a
  u_eq_series := rfl
  value_eq_series := rfl
  representation := F.input_value_ae hd a (by
    intro j; rw [abs_of_nonneg (ha j).1]; exact (ha j).2)
  nonnegative := fun x => (F.value_range a ha x).1
  unit := F.input_unit hd a ha j₀ hunit
  compact := F.commonCompact.of_isClosed_subset isClosed_closure (F.value_support a)
  support := F.value_support a
  smoothOff := F.value_smooth_off a
  squaredEnergy := (F.input_sharp_energy hd a (by
    intro j; rw [abs_of_nonneg (ha j).1]; exact (ha j).2)).1
  normEnergy := (F.input_sharp_energy hd a (by
    intro j; rw [abs_of_nonneg (ha j).1]; exact (ha j).2)).2
  stageFinite := fun j => (F.input_growth hd a ha j).1
  stageGrowth := fun j => (F.input_growth hd a ha j).2

/-- I01: the already chosen family precedes the one bounded input. No
continuity at its accumulation point, extra nesting, or density is added. -/
theorem I01 (hd3 : 3 ≤ d) (F : DisjointPhysicalFamily Ω k) :
    Nonempty (GluedInputResult F (fun _ => 1) (by omega)) :=
  ⟨glue_on_chosen_family F (by omega) (fun _ => 1) (by intro j; norm_num) 0 rfl⟩

/-- I02: the same selected stages have the literal γ^(j+1)/(j+1) rate.
Any later smaller-base estimate or original-base reindexing must be
proved separately; this declaration does not silently change the index. -/
theorem I02 (hd3 : 3 ≤ d) (F : DisjointPhysicalFamily Ω k) :
    ∃ U : GluedInputResult F continuousCoefficient (by omega),
      Continuous U.value ∧
      ∀ j : ℕ, (F.c / F.reaction) * F.γ ^ (j+1) / (j+1 : ℝ) ≤
        (physicalEssentialSup Ω ((F.stage j).ambientOperator Ω (F.inner j)
          (by omega) U.u)).toReal := by
  let U := glue_on_chosen_family F (by omega) continuousCoefficient
    continuousCoefficient_range 0 (by norm_num [continuousCoefficient])
  refine ⟨U, ?_, ?_⟩
  · exact (continuous_input_on_chosen_family F (by omega)).1
  · exact continuous_input_same_index_growth F (by omega)

/-- I07: the actual direct family and its Lipschitz base are fixed
before alpha. The strict logarithmic inequality is used on the same
family and same j. The direct-family producer must supply alpha<=1;
no family-independent pre-degree Holder exponent is asserted here. -/
theorem I07 (hd3 : 3 ≤ d) (F : DisjointPhysicalFamily Ω k)
    (A α Cg : ℝ) (hA : 1 < A) (hα : 0 < α) (hα1 : α ≤ 1)
    (hαgrowth : α < Real.log F.γ / Real.log A) (hCg : 0 < Cg)
    (hLip : ∀ j x y, |F.source j x - F.source j y| ≤ Cg * A ^ (j+1) * dist x y) :
    ∃ U : GluedInputResult F (holderCoefficient A α) (by omega),
      Continuous U.value ∧ HolderBound U.value α ∧ 1 < F.γ * A ^ (-α) ∧
      ∀ j, (F.c / F.reaction) * F.γ * (F.γ * A ^ (-α)) ^ j ≤
        (physicalEssentialSup Ω ((F.stage j).ambientOperator Ω (F.inner j)
          (by omega) U.u)).toReal := by
  let U := glue_on_chosen_family F (by omega) (holderCoefficient A α)
    (holderCoefficient_range A α hA hα) 0 (by simp [holderCoefficient])
  have hreg := holder_input_on_chosen_family F (by omega) A α Cg hA hα hα1 hCg hLip
  exact ⟨U, hreg.1, hreg.2.1, holder_growth_base F.γ A α F.γ_gt_one hA hαgrowth,
    holder_input_same_index_growth F (by omega) A α hA hα⟩

theorem presentation_common_input_catalogue
    (hd3 : 3 ≤ d) (q : ℕ) (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (hP : P.RateClassM) (hne : (Ω : Set (E d)).Nonempty)
    (ell ε : ℝ) (hell : 0 < ell) (hε : 0 < ε) :
    PresentationCommonInput q P (by omega) ell ε := by
  obtain ⟨joins⟩ := hP.2
  exact (I05_selected hd3 q hq P hP.1 joins hne ell ε hell hε).forget

theorem I05 (hd3 : 3 ≤ d) (q : ℕ) (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (hP : P.RateClassM) (hne : (Ω : Set (E d)).Nonempty)
    (ell ε : ℝ) (hell : 0 < ell) (hε : 0 < ε) :
    PresentationCommonInput q P (by omega) ell ε :=
  presentation_common_input_catalogue hd3 q hq P hP hne ell ε hell hε

end RitzPk.Completion.Public
