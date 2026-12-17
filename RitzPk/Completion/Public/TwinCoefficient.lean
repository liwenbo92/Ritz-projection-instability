import RitzPk.Completion.Inputs.CatalogueEnergyBudget
import RitzPk.Completion.Inputs.CatalogueTailGrowth

/-!
# One coefficient system for every grading row

The virtual sibling level indexes amplitudes only. Physical placement
uses the separate absolute level of the chosen host. A finite shift in
each row pays its contribution to the common squared-energy budget.
For each retained row the original exponential base is recovered by
reading a linear tail of the very same catalogue.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzPk.Completion.Inputs Set Filter
open scoped Classical Topology

private theorem cut_exists (ε C : ℝ) (r : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧
      (0 < ε → C * (1/2 : ℝ)^n ≤ ε * (1/2 : ℝ)^(r+1) * (1/2 : ℝ)) := by
  by_cases he : 0 < ε
  · have ht : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hlim : Tendsto (fun n : ℕ => C * (1/2 : ℝ)^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using ht.const_mul C
    have hp : 0 < ε * (1/2 : ℝ)^(r+1) * (1/2 : ℝ) := by positivity
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hp))
    exact ⟨N+1,by omega,fun _ => (hN (N+1) (by omega)).le⟩
  · exact ⟨1,le_rfl,fun h => (he h).elim⟩

def cut (ε C : ℝ) (r : ℕ) : ℕ := (cut_exists ε C r).choose

theorem cut_pos (ε C : ℝ) (r : ℕ) : 1 ≤ cut ε C r :=
  (cut_exists ε C r).choose_spec.1

theorem cut_bound {ε : ℝ} (he : 0 < ε) (C : ℝ) (r j : ℕ) :
    C * (1/2 : ℝ)^(j+cut ε C r) ≤ catalogueNormBudget ε (r,j) := by
  have hc : C * (1/2 : ℝ)^(cut ε C r) ≤ ε * (1/2 : ℝ)^(r+1) * (1/2 : ℝ) :=
    (cut_exists ε C r).choose_spec.2 he
  calc
    _ = C * (1/2 : ℝ)^(cut ε C r) * (1/2 : ℝ)^j := by rw [pow_add]; ring
    _ ≤ ε * (1/2 : ℝ)^(r+1) * (1/2 : ℝ) * (1/2 : ℝ)^j :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = catalogueNormBudget ε (r,j) := by
      simp only [catalogueNormBudget,pow_succ]
      ring

theorem unpair_injective : Function.Injective Nat.unpair := by
  intro i j h
  have he := congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) h
  simpa only [Nat.pair_unpair] using he

def coefficientLevel (i : ℕ) : ℕ :=
  siblingLevel (Nat.unpair i).1 (Nat.unpair i).2

theorem coefficientLevel_pos (i : ℕ) : 0 < coefficientLevel i :=
  siblingLevel_positive _ _

def weight : ℕ → ℝ := levelCoefficient coefficientLevel

theorem weight_pos (i : ℕ) : 0 < weight i :=
  levelCoefficient_pos coefficientLevel coefficientLevel_pos i

theorem weight_spec :
    (∀ j, 0 ≤ weight j ∧ weight j ≤ 1) ∧
      (∃ j, weight j = 1) ∧ FiniteCoefficientSuperlevels weight :=
  ⟨levelCoefficient_range _ coefficientLevel_pos,
    levelCoefficient_attains_one _ coefficientLevel_pos,
    enumeratedSiblingCoefficient_superlevels Nat.unpair unpair_injective⟩

theorem weight_superlevels (δ : ℝ) (hδ : 0 < δ) : {j | δ ≤ weight j}.Finite := by
  apply (weight_spec.2.2 δ hδ).subset
  intro j hj
  change δ ≤ |weight j|
  rw [abs_of_pos (weight_pos j)]
  exact hj

theorem weight_pair (r j : ℕ) :
    weight (Nat.pair r j) =
      (minimumLevel coefficientLevel : ℝ) / (siblingLevel r j : ℝ) := by
  have he : coefficientLevel (Nat.pair r j) = siblingLevel r j := by
    simp [coefficientLevel]
  rw [weight,levelCoefficient,he]

/-- Dividing the initial numerator by `γ` accounts for the `+1` in
`sibling_linear_tail_growth`. Hence the conclusion includes `c = 0`. -/
theorem weight_tail (γ : ℝ) (hγ : 1 < γ) (r c : ℕ) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ J : ℕ,
      γ^J ≤ weight (Nat.pair r (2*J+m)) * γ^((2*J+m)+c) := by
  have hp : 0 < γ := zero_lt_one.trans hγ
  have hA : (0 : ℝ) < minimumLevel coefficientLevel := by
    exact_mod_cast minimumLevel_pos _ coefficientLevel_pos
  obtain ⟨m₀,ht⟩ := sibling_linear_tail_growth
    ((minimumLevel coefficientLevel : ℝ)/γ) γ (div_pos hA hp) hγ r
  refine ⟨m₀,?_⟩
  intro m hm J
  have hden : (0 : ℝ) < siblingLevel r (2*J+m) := by
    exact_mod_cast siblingLevel_positive r (2*J+m)
  rw [weight_pair]
  refine (ht m hm J).trans ?_
  calc
    _ = (minimumLevel coefficientLevel : ℝ) / (siblingLevel r (2*J+m) : ℝ) *
        γ^(2*J+m) := by
      rw [pow_succ]
      field_simp [hp.ne',hden.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hγ.le (by omega)) (div_pos hA hden).le

def demand (t : ℕ) : ℝ := (t : ℝ) + 1

def slope (t : ℕ) : ℝ := 1 + (demand t)⁻¹

theorem demand_pos (t : ℕ) : 0 < demand t := by unfold demand; positivity

theorem slope_gt_one (t : ℕ) : 1 < slope t := by
  unfold slope
  exact lt_add_of_pos_right _ (inv_pos.mpr (demand_pos t))

theorem cofinal {Λ ν : ℝ} (hν : 1 < ν) :
    ∃ t, Λ ≤ demand t ∧ slope t ≤ ν := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max Λ (ν-1)⁻¹)
  have h : max Λ (ν-1)⁻¹ ≤ demand t := by unfold demand; linarith only [ht]
  refine ⟨t,(le_max_left _ _).trans h,?_⟩
  have hi := one_div_le_one_div_of_le (inv_pos.mpr (sub_pos.mpr hν))
    ((le_max_right _ _).trans h)
  rw [one_div,one_div,inv_inv] at hi
  unfold slope
  linarith only [hi]

end RitzPk.Completion.Public.PolynomialHistory.Twin
