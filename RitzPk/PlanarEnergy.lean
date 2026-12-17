import RitzPk.InverseControl

/-!
# The planar obstruction with no uniform bound on the forward maps

The logarithm uses the given reference length. All constants are
chosen before the mesh and the input. No adjacency condition is imposed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric Completion LocalEnergy
open scoped ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

variable (U : TopologicalSpace.Opens (E 2)) (k : ℕ) (hk : 1 ≤ k)
  (ell : ℝ) (hell : 0 < ell) (q : AffineBasis (Fin (2+1)) ℝ (E 2))
  (L : ℝ) (hL : 0 < L)

include hk hell hL in
theorem planarEnergy :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : MappedMesh U), InverseOnly M q L → ∀ u : H01 U,
      physicalEssentialSup U (mappedRitz (by decide) k M u) ≠ ⊤ ∧
      (physicalEssentialSup U (mappedRitz (by decide) k M u)).toReal ≤
        C * Real.sqrt (logScale ell M.minDiameter) * ‖H01_gradient U u‖ := by
  obtain ⟨c,hc,h⟩ := fixed_bound (by decide) hk q L hL
  exact ⟨cost U ell c,cost_pos U ell hc,fun M hM => (h U M hM).planar_solve hc hell⟩

include hk hell hL in
theorem planarEnergyUniform (r R : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : MappedMesh U), UniformInverse M r R L → ∀ u : H01 U,
      physicalEssentialSup U (mappedRitz (by decide) k M u) ≠ ⊤ ∧
      (physicalEssentialSup U (mappedRitz (by decide) k M u)).toReal ≤
        C * Real.sqrt (logScale ell M.minDiameter) * ‖H01_gradient U u‖ := by
  obtain ⟨c,hc,h⟩ := uniform_bound_of_metric (d := 2) (by decide) hk r R L hr hL
  exact ⟨cost U ell c,cost_pos U ell hc,fun M hM => (h U M hM).planar_solve hc hell⟩

include hk hell hL in
theorem planarEnergyGrowth :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ → MappedMesh U) (u : ℕ → H01 U) (D s g : ℝ),
      0 < D → 0 < s → 1 < g → (∀ᶠ j in atTop, InverseOnly (M j) q L) →
      (∀ᶠ j in atTop, logScale ell (M j).minDiameter ≤ D*(1+(j:ℝ))) →
      (∀ᶠ j in atTop, s*g^j ≤
        (physicalEssentialSup U (mappedRitz (by decide) k (M j) (u j))).toReal) →
      (∀ᶠ j in atTop,
        s*g^j / (C * Real.sqrt (logScale ell (M j).minDiameter)) ≤ ‖H01_gradient U (u j)‖ ∧
        (s/(C*Real.sqrt D))*g^j / Real.sqrt (1+(j:ℝ)) ≤ ‖H01_gradient U (u j)‖) ∧
      (∀ b : ℝ, 1 < b → b < g → ∀ᶠ j in atTop, b^j ≤ ‖H01_gradient U (u j)‖) ∧
      Tendsto (fun j => ‖H01_gradient U (u j)‖) atTop atTop := by
  obtain ⟨C,hC,h⟩ := planarEnergy U k hk ell hell q L hL
  refine ⟨C,hC,?_⟩
  intro M u D s g hD hs hg hM hlog houtput
  exact gradient_cost (k := k) M u hC hD hs hg hlog houtput
    (hM.mono fun j hj => (h _ hj (u j)).2)

include hk hell hL in
theorem planarFixedExclusion (M : ℕ → MappedMesh U) (u : H01 U) (D s g : ℝ)
    (hD : 0 < D) (hs : 0 < s) (hg : 1 < g) (hM : ∀ᶠ j in atTop, InverseOnly (M j) q L)
    (hlog : ∀ᶠ j in atTop, logScale ell (M j).minDiameter ≤ D*(1+(j:ℝ))) :
    ∀ᶠ j in atTop, (physicalEssentialSup U (mappedRitz (by decide) k (M j) u)).toReal < s*g^j := by
  obtain ⟨C,hC,h⟩ := planarEnergy U k hk ell hell q L hL
  obtain ⟨b,hb,hbg⟩ := exists_between hg
  filter_upwards [hlog,hM,growth_dominates (by positivity : 0 < s/(C*Real.sqrt D)) hb hbg,
    (tendsto_pow_atTop_atTop_of_one_lt hb).eventually (eventually_gt_atTop ‖H01_gradient U u‖)]
    with j hj hm h₁ h₂
  by_contra! h₃
  have hz := growth_cost hs hg hC hD j
    (zero_lt_one.trans_le (logScale_ge_one _ _)) hj (h₃.trans (h _ hm u).2)
  exact (not_lt.mpr (h₁.trans hz.2)) h₂

end RitzPk
