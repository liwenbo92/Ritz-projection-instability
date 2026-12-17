import RitzPk.FitV8Rates

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8
open RitzMain.Analysis.Sobolev Completion Completion.Inputs Completion.Public MeasureTheory Set Filter
open scoped Topology Distributions
variable {d k : ℕ} {Ω B : TopologicalSpace.Opens (E d)} (D : DisjointPhysicalFamily B k)

theorem summable (hd : 2 ≤ d) (a : ℕ → ℝ) {M : ℝ} (ha : ∀ j, |a j| ≤ M) :
    Summable (fun j => a j • H01_test B (D.source j)) := by
  let m := max M 1
  have hm : 0 < m := zero_lt_one.trans_le (le_max_right _ _)
  have hb (j) : |a j / m| ≤ 1 := by
    rw [abs_div,abs_of_pos hm,div_le_one hm]
    exact (ha j).trans (le_max_left _ _)
  have hs := (D.summable hd (fun j => a j / m) hb).const_smul m
  simpa only [smul_smul,mul_div_cancel₀ _ hm.ne'] using hs

theorem signed_growth (hd : 2 ≤ d) (a : ℕ → ℝ) {M : ℝ} (ha : ∀ j, |a j| ≤ M) (j : ℕ) :
    |a j| * (D.c * D.γ ^ (j+1)) / D.reaction ≤ familyOutput D hd (D.input a) j := by
  refine (reaction_lower_bound B ((D.stage j).ambientSpace B (D.inner j))
    ((D.stage j).ambientOperator B (D.inner j) hd)
    ((D.stage j).trial.ambientRitz_mem B (D.inner j) hd)
    ((D.stage j).trial.ambientRitz_variational B (D.inner j) hd)
    ((D.stage j).trial.ambientSupFinite B (D.inner j))
    (D.dual j) D.reaction_pos (D.fullReaction j) (D.input a) ?_).2
  rw [DisjointPhysicalFamily.input, fixedSeries_pairing B _ (fun i => (D.dual i : H01 B))
    a (summable D hd a ha) D.cross_pairing j, abs_mul]
  exact mul_le_mul_of_nonneg_left (D.signal j) (abs_nonneg _)

theorem realize (hd : 2 ≤ d) (a : ℕ → ℝ) {M : ℝ} (ha : ∀ j, |a j| ≤ M) :
    H01_value B (D.input a) =ᵐ[volume] D.value a ∧
    (Tendsto a atTop (𝓝 0) → Continuous (D.value a)) := by
  let m := max M 1
  have hm : 0 < m := zero_lt_one.trans_le (le_max_right _ _)
  let b := fun j => a j / m
  have hb (j) : |b j| ≤ 1 := by
    unfold b
    rw [abs_div,abs_of_pos hm,div_le_one hm]
    exact (ha j).trans (le_max_left _ _)
  have he (j) : m * b j = a j := mul_div_cancel₀ _ hm.ne'
  have hr : D.input a = m • D.input b := by
    unfold DisjointPhysicalFamily.input fixedSeries
    rw [← tsum_const_smul'']
    simp only [smul_smul,he]
  have hv : D.value a = fun x => m * D.value b x := by
    funext x
    unfold DisjointPhysicalFamily.value
    rw [← tsum_mul_left]
    simp only [← mul_assoc,he]
  rw [hr,hv,map_smul]
  constructor
  · filter_upwards [Lp.coeFn_smul m (H01_value B (D.input b)),D.input_value_ae hd b hb] with x hx h
    exact hx.trans (congrArg (m * ·) h)
  · intro ht
    exact continuous_const.mul (D.value_continuous b hb (by
      simpa only [zero_div] using ht.div_const m))

theorem restrict_input (hd : 2 ≤ d) (a : ℕ → ℝ) {M : ℝ} (ha : ∀ j, |a j| ≤ M)
    (hb : Bornology.IsBounded (Ω : Set (E d))) (h : Ω ≤ B) (hc : D.common ⊆ (Ω : Set (E d))) :
    ∃ u : H01 Ω, H01_inclusion h u = D.input a := by
  let V : DisjointPhysicalFamily B k := { D with
    locality := Ω
    localityBounded := hb
    localityInside := h
    commonLocal := hc }
  let w := fun j => a j • H01_test Ω (V.localSource j)
  have he (j) : H01_inclusion h (w j) = a j • H01_test B (D.source j) := by
    unfold w
    rw [map_smul]
    exact congrArg (a j • ·) (V.localSource_inclusion j)
  have hs := (summable D hd a ha).hasSum.tendsto_sum_nat
  have hc' := (H01_inclusion h).isometry.isClosedEmbedding.isClosed_range
  apply hc'.mem_of_tendsto hs
  exact Eventually.of_forall fun n => ⟨∑ j ∈ Finset.range n, w j,by rw [map_sum]; simp only [he]⟩

end RitzPk.FitV8
