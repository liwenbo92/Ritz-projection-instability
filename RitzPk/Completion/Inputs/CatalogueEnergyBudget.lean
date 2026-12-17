import RitzPk.Completion.Inputs.OpenHostCommonInput
import RitzPk.Completion.Inputs.CatalogueLevelCoefficients
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# An order-independent two-index norm and squared-energy budget

Rows and positive source depths each start at exponent one. The norm
majorant sums to ε₀, and its square sums to ε₀²/9. Any injective
enumeration of retained entries has no larger total. Thus row retention
does not require a monotone enumeration or a degree-uniform source norm.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open Set
open scoped BigOperators Topology

def catalogueNormBudget (ε₀ : ℝ) (p : ℕ × ℕ) : ℝ :=
  ε₀ * (1/2 : ℝ)^(p.1+1) * (1/2 : ℝ)^(p.2+1)

private theorem half_budget_hasSum : HasSum (fun j : ℕ => (1/2 : ℝ)^(j+1)) 1 := by
  have h : HasSum (fun j : ℕ => (1/2 : ℝ)^j) ((1-(1/2 : ℝ))⁻¹) :=
    hasSum_geometric_of_norm_lt_one (by norm_num)
  convert! h.mul_right (1/2 : ℝ) using 1 <;> norm_num [pow_succ]

private theorem quarter_budget_hasSum : HasSum (fun j : ℕ => (1/4 : ℝ)^(j+1)) (1/3) := by
  have h : HasSum (fun j : ℕ => (1/4 : ℝ)^j) ((1-(1/4 : ℝ))⁻¹) :=
    hasSum_geometric_of_norm_lt_one (by norm_num)
  convert! h.mul_right (1/4 : ℝ) using 1 <;> norm_num [pow_succ]

theorem catalogueNormBudget_nonneg (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀) (p : ℕ × ℕ) :
    0 ≤ catalogueNormBudget ε₀ p := by
  unfold catalogueNormBudget
  positivity

theorem catalogueNormBudget_hasSum (ε₀ : ℝ) :
    HasSum (catalogueNormBudget ε₀) ε₀ := by
  have hs := half_budget_hasSum.summable.mul_of_nonneg half_budget_hasSum.summable
    (by intro j; positivity) (by intro j; positivity)
  have hp := half_budget_hasSum.mul half_budget_hasSum hs
  simpa only [mul_one, ← mul_assoc] using! hp.mul_left ε₀

theorem catalogueNormBudget_sq (ε₀ : ℝ) (p : ℕ × ℕ) :
    (catalogueNormBudget ε₀ p)^2 = ε₀^2 *
      ((1/4 : ℝ)^(p.1+1) * (1/4 : ℝ)^(p.2+1)) := by
  have hs (n : ℕ) : ((1/2 : ℝ)^n)^2 = (1/4 : ℝ)^n := by
    rw [pow_two, ← mul_pow]
    norm_num
  simp only [catalogueNormBudget, mul_pow, hs, mul_assoc]

theorem catalogueNormBudget_sq_hasSum (ε₀ : ℝ) :
    HasSum (fun p : ℕ × ℕ => (catalogueNormBudget ε₀ p)^2) (ε₀^2/9) := by
  have hs := quarter_budget_hasSum.summable.mul_of_nonneg quarter_budget_hasSum.summable
    (by intro j; positivity) (by intro j; positivity)
  have hp := (quarter_budget_hasSum.mul quarter_budget_hasSum hs).mul_left (ε₀^2)
  convert! hp using 1
  · funext p
    exact catalogueNormBudget_sq ε₀ p
  · ring

theorem enumeratedCatalogueBudget_summable (ε₀ : ℝ) (address : ℕ → ℕ × ℕ)
    (hinj : Function.Injective address) :
    Summable (fun j => catalogueNormBudget ε₀ (address j)) :=
  (catalogueNormBudget_hasSum ε₀).summable.comp_injective hinj

theorem enumeratedCatalogueSquareBudget (ε₀ : ℝ) (address : ℕ → ℕ × ℕ)
    (hinj : Function.Injective address) :
    Summable (fun j => (catalogueNormBudget ε₀ (address j))^2) ∧
      (∑' j, (catalogueNormBudget ε₀ (address j))^2) ≤ ε₀^2/9 := by
  have hfull := catalogueNormBudget_sq_hasSum ε₀
  have hs : Summable (fun j => (catalogueNormBudget ε₀ (address j))^2) :=
    hfull.summable.comp_injective hinj
  refine ⟨hs, ?_⟩
  rw [← hfull.tsum_eq]
  exact Summable.tsum_le_tsum_of_inj address hinj
    (fun p hp => sq_nonneg _) (fun j => le_rfl) hs hfull.summable

/-- The concrete analytic common input for any injectively enumerated
retained sibling catalogue satisfying the per-entry numerical budget.
The numerical bound is supplied by a separate frozen-bank scaling proof. -/
def commonInputOfBudgetedCatalogue {d : ℕ}
    {Ω : TopologicalSpace.Opens (RitzMain.Analysis.Sobolev.E d)}
    (F : OpenHostSources Ω) (hd : 2 ≤ d)
    (address : ℕ → ℕ × ℕ) (hinj : Function.Injective address)
    (ε₀ ε : ℝ) (hε₀ : 0 ≤ ε₀) (hε : 0 ≤ ε) (hsmall : ε₀/3 ≤ ε)
    (henergy : ∀ j,
      ‖RitzMain.Analysis.Sobolev.H01_gradient Ω
        (RitzMain.Analysis.Sobolev.H01_test Ω (F.source j))‖ ≤
          catalogueNormBudget ε₀ (address j)) : CommonInput Ω ε := by
  let level : ℕ → ℕ := fun j => siblingLevel (address j).1 (address j).2
  have hpos : ∀ j, 0 < level j := fun j => siblingLevel_positive _ _
  let j₀ := Classical.choose (levelCoefficient_attains_one level hpos)
  have hj₀ : levelCoefficient level j₀ = 1 :=
    Classical.choose_spec (levelCoefficient_attains_one level hpos)
  have he2 := enumeratedCatalogueSquareBudget ε₀ address hinj
  apply commonInputOfOpenHostSources F hd (levelCoefficient level)
    (fun j => catalogueNormBudget ε₀ (address j))
    (levelCoefficient_range level hpos)
    (enumeratedSiblingCoefficient_superlevels address hinj) j₀ hj₀
    (enumeratedCatalogueBudget_summable ε₀ address hinj) he2.1 henergy ε hε
  apply he2.2.trans
  have hh : (ε₀/3)^2 ≤ ε^2 :=
    (sq_le_sq₀ (div_nonneg hε₀ (by norm_num)) hε).mpr hsmall
  nlinarith

end RitzPk.Completion.Inputs
