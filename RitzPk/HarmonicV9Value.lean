import RitzPk.BallsV9Main
import RitzPk.Completion.Inputs.DisjointSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace RitzPk.AffineInterior.Harmonic
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation Completion.Inputs Balls
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {r ell : ℝ}

structure Pack (Ω : TopologicalSpace.Opens (E d)) where
  source : ℕ → TestFunction Ω ℝ ⊤
  host : ℕ → Set (E d)
  common : Set (E d)
  commonCompact : IsCompact common
  hostCommon : ∀ j, host j ⊆ common
  disjoint : Pairwise (fun i j => Disjoint (host i) (host j))
  sourceSupport : ∀ j, tsupport (source j : E d → ℝ) ⊆ host j
  sourceRange : ∀ j x, 0 ≤ source j x ∧ source j x ≤ 1
  unit : ∀ j, eLpNorm (source j : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d))) = 1
  bounded : Bornology.IsBounded (Ω : Set (E d))
  CE : ℝ
  pos : 0 ≤ CE
  decay : ∀ j, ‖H01_gradient Ω (H01_test Ω (source j))‖ ≤ CE*(1/2 : ℝ)^j

namespace Pack
variable (F : Pack Ω)
def value (a : ℕ → ℝ) (x : E d) : ℝ := ∑' j, a j * F.source j x

def input (a : ℕ → ℝ) : H01 Ω :=
  fixedSeries Ω (fun j => H01_test Ω (F.source j)) a

theorem summable (hd : 2 ≤ d) (a : ℕ → ℝ) (ha : ∀ j, |a j| ≤ 1) :
    Summable (fun j => a j • H01_test Ω (F.source j)) := by
  refine fixedSeries_summable hd Ω F.bounded _ a ha (2*F.CE)
    (mul_nonneg (by norm_num) F.pos) (fun j => ?_)
  rw [pow_succ]
  linarith only [F.decay j]

theorem source_zero_of_other (x : E d) (j : ℕ) (hj : F.source j x ≠ 0)
    (i : ℕ) (hij : i ≠ j) : F.source i x = 0 := by
  by_contra hi
  have hxj : x ∈ F.host j := F.sourceSupport j (subset_tsupport _ hj)
  have hxi : x ∈ F.host i := F.sourceSupport i (subset_tsupport _ hi)
  exact Set.disjoint_left.mp (F.disjoint hij) hxi hxj

theorem value_at_nonzero (a : ℕ → ℝ) (x : E d) (j : ℕ)
    (hj : F.source j x ≠ 0) : F.value a x = a j * F.source j x := by
  unfold value
  exact tsum_eq_single j (by
    intro i hij
    rw [F.source_zero_of_other x j hj i hij, mul_zero])

theorem value_at_zero (a : ℕ → ℝ) (x : E d)
    (h : ∀ j, F.source j x = 0) : F.value a x = 0 := by
  simp [value, h]

theorem value_range (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) :
    ∀ x, 0 ≤ F.value a x ∧ F.value a x ≤ 1 := by
  intro x
  by_cases h : ∃ j, F.source j x ≠ 0
  · obtain ⟨j, hj⟩ := h
    rw [F.value_at_nonzero a x j hj]
    refine ⟨mul_nonneg (ha j).1 (F.sourceRange j x).1, ?_⟩
    calc
      a j * F.source j x ≤ 1 * F.source j x :=
        mul_le_mul_of_nonneg_right (ha j).2 (F.sourceRange j x).1
      _ = F.source j x := one_mul _
      _ ≤ 1 := (F.sourceRange j x).2
  · have hz : ∀ j, F.source j x = 0 := by simpa using h
    rw [F.value_at_zero a x hz]
    norm_num

theorem value_zero_outside (a : ℕ → ℝ) (x : E d) (hx : x ∉ F.common) :
    F.value a x = 0 := by
  apply F.value_at_zero
  intro j
  by_contra h
  exact hx (F.hostCommon j (F.sourceSupport j (subset_tsupport _ h)))

theorem value_support (a : ℕ → ℝ) : tsupport (F.value a) ⊆ F.common := by
  apply closure_minimal _ F.commonCompact.isClosed
  intro x hx
  by_contra h
  exact hx (F.value_zero_outside a x h)

theorem input_value_ae (hd : 2 ≤ d) (a : ℕ → ℝ)
    (ha : ∀ j, |a j| ≤ 1) :
    H01_value Ω (F.input a) =ᵐ[volume] F.value a := by
  classical
  let ψ : ℕ → TestFunction Ω ℝ ⊤ :=
    fun n => ∑ j ∈ Finset.range n, a j • F.source j
  have hψ (n : ℕ) : H01_test Ω (ψ n) =
      ∑ j ∈ Finset.range n, a j • H01_test Ω (F.source j) := by
    change testInH01Linear Ω (∑ j ∈ Finset.range n, a j • F.source j) = _
    simp only [map_sum, map_smul]
    rfl
  have hψvalue (n : ℕ) (x : E d) :
      ψ n x = ∑ j ∈ Finset.range n, a j * F.source j x := by
    simp [ψ, smul_eq_mul]
  have ht : Tendsto (fun n => H01_test Ω (ψ n)) atTop (𝓝 (F.input a)) := by
    simpa only [hψ, input, fixedSeries] using
      (F.summable hd a ha).hasSum.tendsto_sum_nat
  have htv : Tendsto (fun n => H01_value Ω (H01_test Ω (ψ n))) atTop
      (𝓝 (H01_value Ω (F.input a))) :=
    ((H01_value Ω).continuous.tendsto _).comp ht
  have hpoint (x : E d) : Tendsto (fun n => ψ n x) atTop (𝓝 (F.value a x)) := by
    by_cases hx : ∃ j, F.source j x ≠ 0
    · obtain ⟨j, hj⟩ := hx
      have hevent : (fun n => ψ n x) =ᶠ[atTop] (fun _ => F.value a x) := by
        filter_upwards [eventually_ge_atTop (j+1)] with n hn
        have hjn : j ∈ Finset.range n := Finset.mem_range.mpr (by omega)
        rw [hψvalue, F.value_at_nonzero a x j hj]
        apply Finset.sum_eq_single j
        · intro i hi hij
          rw [F.source_zero_of_other x j hj i hij, mul_zero]
        · intro hjnot
          exact (hjnot hjn).elim
      exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => F.value a x) atTop
        (𝓝 (F.value a x))).congr' hevent.symm
    · have hz : ∀ j, F.source j x = 0 := by simpa using hx
      have heq : (fun n => ψ n x) = (fun _ : ℕ => F.value a x) := by
        funext n
        rw [hψvalue, F.value_at_zero a x hz]
        simp only [hz, mul_zero, Finset.sum_const_zero]
      rw [heq]
      exact tendsto_const_nhds
  obtain ⟨ns, hns, hAE⟩ := (tendstoInMeasure_of_tendsto_Lp htv).exists_seq_tendsto_ae
  have hrepresent : ∀ᵐ x ∂volume, ∀ n,
      H01_value Ω (H01_test Ω (ψ (ns n))) x = ψ (ns n) x :=
    ae_all_iff.mpr (fun n => testPairLinear_value_ae Ω (ψ (ns n)))
  filter_upwards [hAE, hrepresent] with x hx hxe
  exact tendsto_nhds_unique (hx.congr hxe) ((hpoint x).comp hns.tendsto_atTop)

theorem input_unit (hd : 2 ≤ d) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (j₀ : ℕ) (hunit : a j₀ = 1) :
    physicalEssentialSup Ω (F.input a) = 1 := by
  have habs (j : ℕ) : |a j| ≤ 1 := by
    rw [abs_of_nonneg (ha j).1]
    exact (ha j).2
  unfold physicalEssentialSup
  rw [eLpNorm_congr_ae (ae_restrict_of_ae (F.input_value_ae hd a habs))]
  apply le_antisymm
  · rw [eLpNorm_exponent_top]
    simpa only [ENNReal.ofReal_one] using
      (eLpNormEssSup_le_of_ae_bound (f := F.value a)
        (μ := volume.restrict (Ω : Set (E d))) (C := (1 : ℝ))
        (Eventually.of_forall (fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (F.value_range a ha x).1]
          exact (F.value_range a ha x).2)))
  · have hsource : eLpNorm (F.source j₀ : E d → ℝ) ∞
        (volume.restrict (Ω : Set (E d))) = 1 :=
      F.unit j₀
    rw [← hsource]
    apply eLpNorm_mono_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : F.source j₀ x = 0
    · rw [hx, norm_zero]
      exact norm_nonneg _
    · rw [F.value_at_nonzero a x j₀ hx, hunit, one_mul]

end Pack
end RitzPk.AffineInterior.Harmonic
end
