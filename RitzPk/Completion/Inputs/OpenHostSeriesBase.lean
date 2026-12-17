import RitzPk.Completion.Core.AffineInsertionCertificate
import RitzPk.Inputs.FixedInput
import RitzPk.Certificates.PhysicalProfiles

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev MeasureTheory Set Filter
open scoped ENNReal Distributions Topology BigOperators
variable {d : ℕ}

/-- Primitive localized data for a countable, possibly heterogeneous-degree
catalogue. The eventual finite-element degree labels are external to this
record and to the analytic sum. -/
structure OpenHostSources (Ω : TopologicalSpace.Opens (E d)) where
  host : ℕ → TopologicalSpace.Opens (E d)
  inside : ∀ j, host j ≤ Ω
  disjoint : Pairwise (fun i j => Disjoint (host i : Set (E d)) (host j : Set (E d)))
  profile : ∀ j, TestFunction (host j) ℝ ⊤
  range : ∀ j x, 0 ≤ profile j x ∧ profile j x ≤ 1
  peak : ∀ j, ∃ x, profile j x = 1
  locality : TopologicalSpace.Opens (E d)
  localityBounded : Bornology.IsBounded (locality : Set (E d))
  localityInside : locality ≤ Ω
  common : Set (E d)
  commonCompact : IsCompact common
  commonInside : common ⊆ (Ω : Set (E d))
  commonLocal : common ⊆ (locality : Set (E d))
  hostCommon : ∀ j, (host j : Set (E d)) ⊆ common
  accumulation : E d
  accumulationInside : accumulation ∈ (Ω : Set (E d))
  atAccumulation : ∀ j, profile j accumulation = 0
  locallyFiniteOff : ∀ x : E d, x ≠ accumulation →
    ∃ U : Set (E d), IsOpen U ∧ x ∈ U ∧
      {j : ℕ | ∃ y ∈ U, profile j y ≠ 0}.Finite

namespace OpenHostSources
variable {Ω : TopologicalSpace.Opens (E d)} (F : OpenHostSources Ω)

def source (j : ℕ) : TestFunction Ω ℝ ⊤ :=
  affineExtendTest (F.inside j) (F.profile j)

@[simp] theorem source_apply (j : ℕ) (x : E d) :
    F.source j x = F.profile j x := rfl

theorem sourceSupport (j : ℕ) :
    tsupport (F.source j : E d → ℝ) ⊆ (F.host j : Set (E d)) :=
  (F.profile j).tsupport_subset

theorem source_inclusion (j : ℕ) :
    H01_test Ω (F.source j) =
      H01_inclusion (F.inside j) (H01_test (F.host j) (F.profile j)) :=
  affineExtendTest_H01 (F.inside j) (F.profile j)

theorem sourceGradient (j : ℕ) : ∀ᵐ x ∂volume,
    x ∉ (F.host j : Set (E d)) →
      H01_gradient Ω (H01_test Ω (F.source j)) x = 0 := by
  rw [F.source_inclusion j, H01_inclusion_gradient]
  exact (H01_zero_outside (F.host j) (H01_test (F.host j) (F.profile j)).property).2

/-- This source is the identical function in a fixed bounded locality. -/
def localSource (j : ℕ) : TestFunction F.locality ℝ ⊤ :=
  ⟨F.source j, (F.source j).contDiff, (F.source j).hasCompactSupport,
    (F.sourceSupport j).trans ((F.hostCommon j).trans F.commonLocal)⟩

theorem localSource_inclusion (j : ℕ) :
    H01_inclusion F.localityInside (H01_test F.locality (F.localSource j)) =
      H01_test Ω (F.source j) := by
  apply Subtype.ext
  change testPairLinear F.locality (F.localSource j) = testPairLinear Ω (F.source j)
  apply Prod.ext
  · apply Lp.ext
    exact (testPairLinear_value_ae F.locality (F.localSource j)).trans
      (testPairLinear_value_ae Ω (F.source j)).symm
  · apply Lp.ext
    exact (testPairLinear_gradient_ae F.locality (F.localSource j)).trans
      (testPairLinear_gradient_ae Ω (F.source j)).symm

def value (a : ℕ → ℝ) (x : E d) : ℝ := ∑' j, a j * F.source j x

def input (a : ℕ → ℝ) : H01 Ω :=
  fixedSeries Ω (fun j => H01_test Ω (F.source j)) a

/-- An arbitrary summable numerical norm budget suffices; its index need
not follow host size, degree, source depth or any geometric clock. -/
theorem summable (hd : 2 ≤ d) (a e : ℕ → ℝ)
    (ha : ∀ j, |a j| ≤ 1) (he : Summable e)
    (henergy : ∀ j, ‖H01_gradient Ω (H01_test Ω (F.source j))‖ ≤ e j) :
    Summable (fun j => a j • H01_test Ω (F.source j)) := by
  obtain ⟨K, hK, hbound⟩ :=
    exists_H01_gradient_norm_equivalence hd F.locality F.localityBounded
  have hgraph (j : ℕ) : ‖H01_test Ω (F.source j)‖ ≤
      K * ‖H01_gradient Ω (H01_test Ω (F.source j))‖ := by
    rw [← F.localSource_inclusion j, H01_inclusion_gradient,
      (H01_inclusion F.localityInside).norm_map]
    exact (hbound _).2
  apply Summable.of_norm_bounded (g := fun j => K * e j) (he.mul_left K)
  intro j
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |a j| * ‖H01_test Ω (F.source j)‖ ≤ 1 * ‖H01_test Ω (F.source j)‖ :=
      mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _)
    _ = ‖H01_test Ω (F.source j)‖ := one_mul _
    _ ≤ K * ‖H01_gradient Ω (H01_test Ω (F.source j))‖ := hgraph j
    _ ≤ K * e j := mul_le_mul_of_nonneg_left (henergy j) hK.le

/-- Locality of an arbitrary entire local H01 dual, without a compact-host
separation or any finite-element space for the other source. -/
theorem cross_local_dual (i j : ℕ) (hij : i ≠ j) (z : H01 (F.host j)) :
    H01_dirichlet Ω (H01_test Ω (F.source i))
      (H01_inclusion (F.inside j) z) = 0 := by
  apply dirichlet_cross_zero Ω _ _ (F.host i : Set (E d)) (F.host j : Set (E d))
    (F.disjoint hij) (F.sourceGradient i)
  rw [H01_inclusion_gradient]
  exact (H01_zero_outside (F.host j) z.property).2

theorem cross_sources (i j : ℕ) (hij : i ≠ j) :
    H01_dirichlet Ω (H01_test Ω (F.source i))
      (H01_test Ω (F.source j)) = 0 := by
  rw [F.source_inclusion j]
  exact F.cross_local_dual i j hij (H01_test (F.host j) (F.profile j))

theorem source_zero_of_other (x : E d) (j : ℕ) (hj : F.source j x ≠ 0)
    (i : ℕ) (hij : i ≠ j) : F.source i x = 0 := by
  by_contra hi
  have hxj : x ∈ (F.host j : Set (E d)) := F.sourceSupport j (subset_tsupport _ hj)
  have hxi : x ∈ (F.host i : Set (E d)) := F.sourceSupport i (subset_tsupport _ hi)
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
    exact ⟨mul_nonneg (ha j).1 (F.range j x).1,
      (mul_le_mul_of_nonneg_right (ha j).2 (F.range j x).1).trans
        (by simpa only [one_mul] using (F.range j x).2)⟩
  · have hz : ∀ j, F.source j x = 0 := by simpa using h
    rw [F.value_at_zero a x hz]
    norm_num

theorem value_peak (a : ℕ → ℝ) (j₀ : ℕ) (ha : a j₀ = 1) :
    ∃ x, F.value a x = 1 := by
  obtain ⟨x, hx⟩ := F.peak j₀
  have hx' : F.source j₀ x ≠ 0 := by simpa only [source_apply, hx] using (one_ne_zero : (1 : ℝ) ≠ 0)
  refine ⟨x, ?_⟩
  rw [F.value_at_nonzero a x j₀ hx', ha, source_apply, hx, one_mul]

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

theorem value_at_accumulation (a : ℕ → ℝ) : F.value a F.accumulation = 0 :=
  F.value_at_zero a F.accumulation (fun j => F.atAccumulation j)

/-- The actual H01 limit equals the pointwise locally finite series a.e.
A.e. subsequence convergence is used only to identify the representative;
no finite measure of the ambient open set is needed. -/
theorem input_value_ae (a : ℕ → ℝ)
    (hs : Summable (fun j => a j • H01_test Ω (F.source j))) :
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
    simp [ψ, Finset.sum_apply, smul_eq_mul]
  have ht : Tendsto (fun n => H01_test Ω (ψ n)) atTop (𝓝 (F.input a)) := by
    simpa only [hψ, input, fixedSeries] using hs.hasSum.tendsto_sum_nat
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

end OpenHostSources
end RitzPk.Completion.Inputs
