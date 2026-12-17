import RitzPk.Completion.Public.PolynomialChartLift
import RitzPk.Completion.Geometry.HostCoarseNodalBounds
import RitzMain.Realization.LevelRayEstimates
import RitzPk.Completion.Core.TestApproximation

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open RitzPk.Completion.Geometry.FaithfulLift
open scoped NNReal ENNReal Distributions Classical Topology

variable {d k : ℕ} {Ω D B : TopologicalSpace.Opens (E d)}
  {U : MappedMesh Ω} {V : MappedMesh D} {K : ℝ≥0} {f : Fin U.n ≃ Fin V.n}

namespace ChartLift
variable (Z : ChartLift U V f K)

theorem inverse_error {a b : ℝ≥0}
    (ha : ∀ x, dist (Z.home x) x ≤ (a:ℝ))
    (hb : ∀ x y, dist (Z.home x-x) (Z.home y-y) ≤ (b:ℝ) * dist x y) :
    (∀ x, ‖Z.home.symm x-x‖ ≤ (a:ℝ)) ∧
      LipschitzWith (b*K) (fun x => Z.home.symm x-x) := by
  constructor
  · intro x
    have hx := ha (Z.home.symm x)
    rw [Z.home.apply_symm_apply, dist_eq_norm, norm_sub_rev] at hx
    exact hx
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hb (Z.home.symm x) (Z.home.symm y)
    rw [Z.home.apply_symm_apply, Z.home.apply_symm_apply, ← neg_sub (Z.home.symm x),
      ← neg_sub (Z.home.symm y), dist_neg_neg] at h
    rw [NNReal.coe_mul, mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (Z.invLip.dist_le_mul x y) b.coe_nonneg)

theorem test_bound (k : ℕ) (hΩ : Ω ≤ B) (hD : D ≤ B)
    (hB : Bornology.IsBounded (B : Set (E d)))
    (φ : TestFunction Ω ℝ ⊤) {L L₀ a b : ℝ≥0}
    (hφ : LipschitzWith L₀ (φ : E d → ℝ))
    (hφ' : LipschitzWith L (fderiv ℝ (φ : E d → ℝ)))
    (ha : ∀ x, dist (Z.home x) x ≤ (a:ℝ))
    (hb : ∀ x y, dist (Z.home x-x) (Z.home y-y) ≤ (b:ℝ) * dist x y) :
    ‖H01_gradient B (H01_inclusion hD ((Z.transport k).map (H01_test Ω φ)) -
      H01_inclusion hΩ (H01_test Ω φ))‖ ≤
      ((L:ℝ)*a + (L₀:ℝ)*(b*K:ℝ)) *
        Real.sqrt (volume (closure (B : Set (E d)))).toReal := by
  let g : E d → ℝ := (φ : E d → ℝ) ∘ (Z.home.symm : E d → E d)
  let w : E d → ℝ := fun x => g x - φ x
  have hsg : tsupport g ⊆ (D : Set (E d)) := by
    rw [← Z.image]
    intro x hx
    have hy := tsupport_comp_subset_preimage (φ : E d → ℝ) Z.home.symm.continuous hx
    exact ⟨Z.home.symm x, φ.tsupport_subset hy, Z.home.apply_symm_apply x⟩
  have hs : tsupport w ⊆ (B : Set (E d)) := by
    have hu : tsupport g ∪ tsupport (φ : E d → ℝ) ⊆ (B : Set (E d)) :=
      Set.union_subset (hsg.trans hD) (φ.tsupport_subset.trans hΩ)
    refine Set.Subset.trans ?_ hu
    apply closure_minimal _ (isClosed_closure.union isClosed_closure)
    intro x hx
    by_cases hg : g x ≠ 0
    · exact Or.inl (subset_tsupport g hg)
    · refine Or.inr (subset_tsupport _ ?_)
      intro hz
      exact hx (by simp [w, not_ne_iff.mp hg, hz])
  have hc : HasCompactSupport w :=
    (φ.hasCompactSupport.comp_homeomorph Z.home.symm).sub φ.hasCompactSupport
  obtain ⟨hn, hl⟩ := Z.inverse_error ha hb
  let W : E d → E d := fun x => Z.home.symm x-x
  have hw : LipschitzWith (L*a + L₀*(b*K)) w := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hr (z : E d) : levelRay W z 1 = Z.home.symm z := by
      simp only [levelRay, W, one_smul]
      abel
    have h := abs_levelRay_difference_sub_le
      (φ.contDiff.differentiable (by simp)) hφ' hφ W hl hn x y 1
    simpa only [hr, abs_one, one_mul, NNReal.coe_add, NNReal.coe_mul,
      Real.dist_eq, w, g, Function.comp_apply] using h
  have he : H01_inclusion hD ((Z.transport k).map (H01_test Ω φ)) -
      H01_inclusion hΩ (H01_test Ω φ) = Geometry.Host.compactSourceH01 hw hc B hs := by
    apply H01_value_injective B
    rw [map_sub, H01_inclusion_value, H01_inclusion_value]
    apply Lp.ext
    have hv : H01_value B (Geometry.Host.compactSourceH01 hw hc B hs) =ᵐ[volume] w :=
      MemLp.coeFn_toLp (hw.continuous.memLp_of_hasCompactSupport hc)
    refine EventuallyEq.trans (Lp.coeFn_sub _ _) (EventuallyEq.trans ?_ hv.symm)
    filter_upwards [(Z.transport k).representation (H01_test Ω φ),
      ae_symm Z.home Z.lip (testPairLinear_value_ae Ω φ), testPairLinear_value_ae Ω φ]
      with x h1 h2 h3
    change H01_value D ((Z.transport k).map (H01_test Ω φ)) x -
      H01_value Ω (H01_test Ω φ) x = φ (Z.home.symm x) - φ x
    exact congrArg₂ (· - ·) (h1.trans h2) h3
  rw [he]
  simpa only [NNReal.coe_add, NNReal.coe_mul] using
    Geometry.Host.compactSourceH01_gradient_L2_bound hw hc hs _
      hB.isCompact_closure (hs.trans subset_closure)

end ChartLift

/-- Upgrade convergence on compact smooth sources to the entire
original domain. Use the norm of the inclusion on both sides. -/
theorem ambient_density (hΩ : Ω ≤ B) (T : ℕ → H01 Ω →ₗ[ℝ] H01 B)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ j u, ‖T j u‖ ≤ C * ‖u‖)
    (ht : ∀ φ : TestFunction Ω ℝ ⊤, Tendsto
      (fun j => ‖T j (H01_test Ω φ) - H01_inclusion hΩ (H01_test Ω φ)‖) atTop (𝓝 0))
    (u : H01 Ω) : Tendsto (fun j => ‖T j u - H01_inclusion hΩ u‖) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨φ,hφ⟩ := (mem_H01_iff_test_sequence Ω (u : GraphL2 d)).mp u.property
  have hp : 0 < C+1 := by linarith
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 (H01_test_tendsto_of_pair Ω φ u hφ)
    ((ε/2)/(C+1)) (div_pos (half_pos hε) hp)
  let v := H01_test Ω (φ n)
  have hv : ‖u-v‖*(C+1) < ε/2 := by
    apply (lt_div_iff₀ hp).mp
    have hn' := hn n le_rfl
    rw [dist_eq_norm, norm_sub_rev] at hn'
    exact hn'
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((ht (φ n)).eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨N, ?_⟩
  intro j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have htj : ‖T j v - H01_inclusion hΩ v‖ < ε/2 := hN j hj
  have he : T j u - H01_inclusion hΩ u =
      T j (u-v) + (T j v - H01_inclusion hΩ v) - H01_inclusion hΩ (u-v) := by
    rw [map_sub, map_sub]
    abel
  rw [he]
  apply lt_of_le_of_lt (norm_sub_le _ _)
  rw [(H01_inclusion hΩ).norm_map]
  have hx := norm_add_le (T j (u-v)) (T j v - H01_inclusion hΩ v)
  linarith [hbound j (u-v)]

/-- One fixed ambient graph norm and a uniform bi-Lipschitz bound.
The residual functions may vary independently and need no derivative. -/
theorem strong_chart_limit {D : ℕ → TopologicalSpace.Opens (E d)}
    {X : ℕ → MappedMesh Ω} {Y : ∀ j, MappedMesh (D j)}
    {e : ∀ j, Fin (X j).n ≃ Fin (Y j).n}
    (Z : ∀ j, ChartLift (X j) (Y j) (e j) K)
    (k : ℕ) (hd : 2 ≤ d) (hΩ : Ω ≤ B) (hD : ∀ j, D j ≤ B)
    (hB : Bornology.IsBounded (B : Set (E d)))
    (a b : ℕ → ℝ≥0) (ha : Tendsto (fun j => (a j : ℝ)) atTop (𝓝 0))
    (hb : Tendsto (fun j => (b j : ℝ)) atTop (𝓝 0))
    (ha' : ∀ j x, dist ((Z j).home x) x ≤ (a j:ℝ))
    (hb' : ∀ j x y, dist ((Z j).home x-x) ((Z j).home y-y) ≤ (b j:ℝ) * dist x y)
    (u : H01 Ω) : Tendsto (fun j => ‖H01_inclusion (hD j) (((Z j).transport k).map u) -
      H01_inclusion hΩ u‖) atTop (𝓝 0) := by
  let T : ℕ → H01 Ω →ₗ[ℝ] H01 B := fun j =>
    (H01_inclusion (hD j)).toLinearMap.comp ((Z j).transport k).map.toLinearMap
  have hc : 0 ≤ graphCost d K := by unfold graphCost; positivity
  refine ambient_density hΩ T hc ?_ ?_ u
  · intro j v
    change ‖H01_inclusion (hD j) (((Z j).transport k).map v)‖ ≤ _
    rw [(H01_inclusion (hD j)).norm_map]
    exact (Z j).norm_bound k v
  · intro φ
    obtain ⟨L₀, hφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      φ.hasCompactSupport φ.contDiff (by simp)
    have htestOrder : ContDiff ℝ 2 (φ : E d → ℝ) := φ.contDiff.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
    have hder : ContDiff ℝ 1 (fderiv ℝ (φ : E d → ℝ)) :=
      htestOrder.fderiv_right (by norm_num)
    obtain ⟨L, hφ'⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv ℝ) hder one_ne_zero
    obtain ⟨P, hP, hbound⟩ := exists_H01_gradient_norm_equivalence hd B hB
    let V := Real.sqrt (volume (closure (B : Set (E d)))).toReal
    have hlim : Tendsto (fun j =>
        P * (((L:ℝ)*(a j:ℝ) + (L₀:ℝ)*((b j:ℝ)*(K:ℝ))) * V)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul, add_zero] using
        (((ha.const_mul (L:ℝ)).add ((hb.mul_const (K:ℝ)).const_mul (L₀:ℝ))).mul_const V).const_mul P
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ hlim
    intro j
    exact (hbound _).2.trans (mul_le_mul_of_nonneg_left
      ((Z j).test_bound k hΩ (hD j) hB φ hφ hφ' (a := a j) (b := b j)
        (ha' j) (hb' j)) hP.le)

end RitzPk.Completion.Public.PolynomialHistory
