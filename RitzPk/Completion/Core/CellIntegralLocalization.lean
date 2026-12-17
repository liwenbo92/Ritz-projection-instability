import RitzPk.Completion.Core.Domains
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Local-to-global limits on the actual finite cell partitions

An actual almost-everywhere uniform density bound controls the remainder
outside a compact subset of the bounded ambient domain. The cells are
almost everywhere disjoint, so this estimate pays the remainder volume
once, independently of the number of cells. All costs remain ENNReal.

This lemma does not infer any derivative bound or any coordinate
necessity theorem. Its later application supplies the bound from the
complete nodal construction and the original global inverse premise.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.CellIntegral
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical BigOperators Topology ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def cost (M : MappedMesh Ω) (g : Fin M.n → E d → ℝ≥0∞)
    (K : Set (E d)) : ℝ≥0∞ :=
  ∑ i, ∫⁻ x in K ∩ (M.T i).cell, g i x

theorem cost_mono (M : MappedMesh Ω) (g : Fin M.n → E d → ℝ≥0∞)
    {K U : Set (E d)} (hKU : K ⊆ U) : cost M g K ≤ cost M g U := by
  apply Finset.sum_le_sum
  intro i _
  exact lintegral_mono_set (inter_subset_inter_left _ hKU)

theorem sum_cell_volume_le (M : MappedMesh Ω) {K : Set (E d)}
    (hK : MeasurableSet K) :
    (∑ i, volume (K ∩ (M.T i).cell)) ≤ volume K := by
  have hd : Pairwise (fun i j => AEDisjoint volume
      (K ∩ (M.T i).cell) (K ∩ (M.T j).cell)) :=
    fun i j hij => (M.aeDisjoint hij).mono inter_subset_right inter_subset_right
  calc
    _ = volume (⋃ i, K ∩ (M.T i).cell) := by
      rw [measure_iUnion₀ hd
        (fun i => (hK.inter (M.T i).compactCell.measurableSet).nullMeasurableSet),tsum_fintype]
    _ ≤ volume K := measure_mono (iUnion_subset (fun _ => inter_subset_left))

theorem cost_le_volume (M : MappedMesh Ω) (g : Fin M.n → E d → ℝ≥0∞)
    {C : ℝ≥0∞} (hC : ∀ i, ∀ᵐ x ∂volume.restrict (M.T i).cell, g i x≤C)
    {K : Set (E d)} (hK : MeasurableSet K) :
    cost M g K ≤ C*volume K := by
  calc
    _ ≤ ∑ i, C*volume (K ∩ (M.T i).cell) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ∫⁻ _x in K ∩ (M.T i).cell, C := lintegral_mono_ae
          ((hC i).filter_mono (ae_mono (Measure.restrict_mono_set volume inter_subset_right)))
        _ = _ := by simp only [setLIntegral_const]
    _ = C*(∑ i, volume (K ∩ (M.T i).cell)) := by rw [Finset.mul_sum]
    _ ≤ C*volume K := mul_le_mul_left' (sum_cell_volume_le M hK) C

theorem cost_split_le (M : MappedMesh Ω) (g : Fin M.n → E d → ℝ≥0∞)
    {K : Set (E d)} (hKΩ : K ⊆ (Ω : Set (E d))) :
    cost M g (Ω : Set (E d)) ≤ cost M g K+cost M g ((Ω : Set (E d)) \ K) := by
  rw [cost,cost,cost,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have he : (Ω : Set (E d)) ∩ (M.T i).cell =
      (K ∩ (M.T i).cell) ∪ (((Ω : Set (E d)) \ K) ∩ (M.T i).cell) := by
    ext x
    constructor
    · rintro ⟨hxΩ,hxi⟩
      by_cases hxK : x∈K
      · exact Or.inl ⟨hxK,hxi⟩
      · exact Or.inr ⟨⟨hxΩ,hxK⟩,hxi⟩
    · rintro (⟨hxK,hxi⟩ | ⟨⟨hxΩ,_⟩,hxi⟩)
      · exact ⟨hKΩ hxK,hxi⟩
      · exact ⟨hxΩ,hxi⟩
  rw [he]
  exact lintegral_union_le _ _ _

/-- Compact interior tests characterize the global limit when a single
actual density bound holds on every cell and index. Boundedness comes
from the literal finite mapped mesh itself. -/
theorem local_iff_global (M : ℕ → MappedMesh Ω)
    (g : ∀ j, Fin (M j).n → E d → ℝ≥0∞)
    {C : ℝ} (hC : 0≤C)
    (bound : ∀ j i, ∀ᵐ x ∂volume.restrict ((M j).T i).cell,
      g j i x≤ENNReal.ofReal C) :
    (∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
      Tendsto (fun j => cost (M j) (g j) K) atTop (𝓝 0)) ↔
    Tendsto (fun j => cost (M j) (g j) (Ω : Set (E d))) atTop (𝓝 0) := by
  constructor
  · intro hlocal
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    by_cases htop : ε=⊤
    · exact Eventually.of_forall (fun _ => htop ▸ le_top)
    have hreal : 0<ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
    let δ : ℝ := ε.toReal/(2*(C+1))
    have hδ : 0<δ := div_pos hreal (by positivity)
    have hfinite : volume (Ω : Set (E d))≠⊤ :=
      (M 0).bounded.measure_lt_top.ne
    obtain ⟨K,hKΩ,hK,hrem⟩ := Ω.isOpen.measurableSet.exists_isCompact_sdiff_lt
      hfinite (ENNReal.ofReal_pos.mpr hδ).ne'
    have hhalf : (0 : ℝ≥0∞)<ENNReal.ofReal (ε.toReal/2) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    filter_upwards [(hlocal K hK hKΩ).eventually (gt_mem_nhds hhalf)] with j hj
    have hsmall : ε.toReal/2+C*δ≤ε.toReal := by
      have he : (2*(C+1))*δ=ε.toReal := by
        dsimp only [δ]
        field_simp
      nlinarith [mul_nonneg hC hδ.le]
    calc
      _ ≤ cost (M j) (g j) K+
          cost (M j) (g j) ((Ω : Set (E d)) \ K) := cost_split_le _ _ hKΩ
      _ ≤ ENNReal.ofReal (ε.toReal/2)+
          ENNReal.ofReal C*volume ((Ω : Set (E d)) \ K) :=
        add_le_add hj.le (cost_le_volume _ _ (bound j)
          (Ω.isOpen.measurableSet.diff hK.measurableSet))
      _ ≤ ENNReal.ofReal (ε.toReal/2)+ENNReal.ofReal C*ENNReal.ofReal δ :=
        add_le_add le_rfl (mul_le_mul_left' hrem.le _)
      _ = ENNReal.ofReal (ε.toReal/2+C*δ) := by
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg hC hδ.le),
          ENNReal.ofReal_mul hC]
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal hsmall
      _ = ε := ENNReal.ofReal_toReal htop
  · intro global K _ hKΩ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds global
      (Eventually.of_forall (fun _ => bot_le))
      (Eventually.of_forall (fun j => cost_mono (M j) (g j) hKΩ))

end RitzPk.Completion.CellIntegral
