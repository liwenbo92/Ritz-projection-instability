import RitzPk.CatalogV9Positive
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory PositiveTests
open scoped Classical ENNReal Topology Distributions
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {C : StructuralConstants d Ω}
  {hd : 2 ≤ d} {ell Λ ν : ℝ}

open Geometry.FixedGrid

open Metric

theorem catalogue_size_v09 (B : MappedCatalogue Ω) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ i, (B.realization i).mesh.maxDiameter ≤ ℓ := by
  refine ⟨diam (closure (Ω : Set (E d))) + 1, by positivity, fun i => ?_⟩
  let M := (B.realization i).mesh
  apply csSup_le M.diameterValues_nonempty
  rintro _ ⟨t,rfl⟩
  have hs : (M.T t).cell ⊆ closure (Ω : Set (E d)) := by
    rw [M.cover]
    exact subset_iUnion (fun j => (M.T j).cell) t
  exact (diam_mono hs M.bounded.closure).trans (le_add_of_nonneg_right zero_le_one)

theorem corollary_D4 (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : MappedCatalogue Ω) (normalized : B.GloballyNormalized)
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ (ℓ : ℝ) (C : StructuralConstants d Ω) (K : ℝ), 0 < ℓ ∧ 0 < K ∧
    ∀ requested : ℕ → ℕ, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ X : EveryMemberCompletion B k hd C ℓ Λ ν requested,
        X.family.Positive ∧ X.family.H01Converges ∧
        ∃ c β : ℝ, 0 < c ∧ 0 < β ∧ ∀ i,
          let n := X.family.depth i
          let m := linearLevel X.offset X.slope n
          let Y := (X.completion i).finalMesh
          i+1 ≤ n ∧ requested i ≤ m ∧
          (X.completion i).prepared = dyadicMesh (B.realization i) m ∧
          (∀ p, ((B.realization i).mesh.pkStage p).V ≤ (Y.pkStage p).V) ∧
          Y.MetricBounds K ∧
          c * Y.minDiameter ^ (-β) ≤ C.signal*C.growth^n ∧
          C.signal*C.growth^n ≤ X.family.output i ∧
          (3 ≤ d → ‖H01_gradient (X.family.stage i).trial.D
            (H01_test _ (X.family.source i))‖ ≤ C.sourceEnergy*(1/2 : ℝ)^(i+1)) := by
  obtain ⟨ℓ,hℓ,hsize⟩ := catalogue_size_v09 B
  obtain ⟨C,K,hK,h⟩ := enumerated_v09 hd k hk B normalized hne ℓ hℓ hsize
  refine ⟨ℓ,C,K,hℓ,hK,?_⟩
  intro req Λ ν hΛ hν
  obtain ⟨X,hp,hX⟩ := h req Λ ν hΛ hν
  let β := Real.log C.growth/(2*X.logConstant)
  have hβ : 0 < β := div_pos (Real.log_pos C.growth_gt_one)
    (mul_pos (by norm_num) X.logConstant_pos)
  refine ⟨X,hp,X.family.H01Converges_of_approximation (B.realization 0).mesh.bounded X.approximation,
    C.signal*ℓ^β,β,mul_pos C.signal_pos (Real.rpow_pos_of_pos hℓ _),hβ,?_⟩
  intro i n m Y
  have hn : i+1 ≤ n := by
    unfold n
    rw [X.depth_formula]
    exact enumerationDepth_label _ _ _ _
  have hn' : X.obligation i ≤ n := by
    unfold n
    rw [X.depth_formula]
    exact enumerationDepth_obligation _ _ _ _
  refine ⟨hn,(X.requested_le i).trans (hn'.trans
    (SuppliedFamily.depth_le_linearLevel _ _ _ X.slope_pos)),(hX i).2,
    (X.completion i).original_space_le,(hX i).1,?_,X.family.growth i,?_⟩
  · have hμ : (X.family.stage i).minimum = Y.minDiameter := by rw [X.stage_eq]; rfl
    have hpos := X.family.minimumPositive i
    have hpow := SuppliedFamily.actual_power_from_linear_log hℓ hpos C.signal_pos
      C.growth_gt_one X.logConstant_pos (X.family.depthPositive i) (X.log_actual_depth i)
      (le_refl _)
    rw [hμ] at hpow hpos
    rw [Real.div_rpow hℓ.le hpos.le] at hpow
    rw [Real.rpow_neg hpos.le,mul_assoc,← div_eq_mul_inv]
    exact hpow
  · intro hd3
    apply (X.family.energy hd3 i).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
      C.sourceEnergy_nonneg

end RitzPk.Completion.Public
