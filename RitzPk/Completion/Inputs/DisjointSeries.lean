import RitzPk.Completion.Core.PhysicalFamilies
import RitzPk.Completion.Geometry.SupportedPositiveLift
import RitzPk.Inputs.FixedInput

/-! Family-first fixed physical inputs. The family contains actual meshes,
full trial spaces and supported physical duals. Orthogonality is derived
from actual disjoint gradient supports. No mesh resolves the other source
bumps merely because they occur in the common input. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev MeasureTheory Set Filter
open scoped ENNReal Distributions Topology BigOperators
variable {d : ℕ}

/-- The geometric construction supplies this data before the coefficient
sequence is chosen. It contains no fixed-input growth conclusion. -/
structure DisjointPhysicalFamily (Ω : TopologicalSpace.Opens (E d)) (k : ℕ) where
  locality : TopologicalSpace.Opens (E d)
  localityBounded : Bornology.IsBounded (locality : Set (E d))
  localityInside : locality ≤ Ω
  stage : ℕ → PhysicalStage d k
  inner : ∀ j, (stage j).trial.D ≤ Ω
  source : ℕ → TestFunction Ω ℝ ⊤
  dual : ∀ j, (stage j).ambientSpace Ω (inner j)
  host : ℕ → Set (E d)
  disjoint : Pairwise (fun i j => Disjoint (host i) (host j))
  hostCompact : ∀ j, IsCompact (host j)
  hostInside : ∀ j, host j ⊆ ((stage j).trial.D : Set (E d))
  common : Set (E d)
  commonCompact : IsCompact common
  commonInside : common ⊆ (Ω : Set (E d))
  commonLocal : common ⊆ (locality : Set (E d))
  hostCommon : ∀ j, host j ⊆ common
  sourceSupport : ∀ j, tsupport (source j : E d → ℝ) ⊆ host j
  sourceGradient : ∀ j, ∀ᵐ x ∂volume, x ∉ host j →
    H01_gradient Ω (H01_test Ω (source j)) x = 0
  dualGradient : ∀ j, ∀ᵐ x ∂volume, x ∉ host j →
    H01_gradient Ω (dual j : H01 Ω) x = 0
  sourceRange : ∀ j x, 0 ≤ source j x ∧ source j x ≤ 1
  sourcePeak : ∀ j, ∃ x, source j x = 1
  accumulation : E d
  accumulationInside : accumulation ∈ (Ω : Set (E d))
  sourceAtAccumulation : ∀ j, source j accumulation = 0
  locallyFiniteOff : ∀ x : E d, x ≠ accumulation →
    ∃ U : Set (E d), IsOpen U ∧ x ∈ U ∧
      {j : ℕ | ∃ y ∈ U, source j y ≠ 0}.Finite
  c : ℝ
  γ : ℝ
  reaction : ℝ
  CE : ℝ
  c_pos : 0 < c
  γ_gt_one : 1 < γ
  reaction_pos : 0 < reaction
  CE_nonneg : 0 ≤ CE
  energy : ∀ j, ‖H01_gradient Ω (H01_test Ω (source j))‖ ≤ CE * (1/2 : ℝ) ^ (j+1)
  signal : ∀ j, c * γ ^ (j+1) ≤
    |H01_dirichlet Ω (H01_test Ω (source j)) (dual j)|
  fullReaction : ∀ j, ∀ v : (stage j).ambientSpace Ω (inner j),
    |H01_dirichlet Ω v (dual j)| ≤ reaction * (physicalEssentialSup Ω v).toReal

namespace DisjointPhysicalFamily
variable {Ω : TopologicalSpace.Opens (E d)} {k : ℕ}
  (F : DisjointPhysicalFamily Ω k)

def value (a : ℕ → ℝ) (x : E d) : ℝ := ∑' j, a j * F.source j x

def input (a : ℕ → ℝ) : H01 Ω :=
  fixedSeries Ω (fun j => H01_test Ω (F.source j)) a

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

/-- Localization supplies Poincaré even when the ambient Ω is unbounded.
The actual zero-extension map is an isometry of the graph norms. -/
theorem summable (hd : 2 ≤ d) (a : ℕ → ℝ) (ha : ∀ j, |a j| ≤ 1) :
    Summable (fun j => a j • H01_test Ω (F.source j)) := by
  obtain ⟨K, hK, hbound⟩ := exists_H01_gradient_norm_equivalence hd F.locality F.localityBounded
  have hgraph (j : ℕ) : ‖H01_test Ω (F.source j)‖ ≤
      K * ‖H01_gradient Ω (H01_test Ω (F.source j))‖ := by
    have he := F.localSource_inclusion j
    rw [← he, H01_inclusion_gradient, (H01_inclusion F.localityInside).norm_map]
    exact (hbound _).2
  apply Summable.of_norm_bounded (g := fun j : ℕ => K * F.CE * (1/2 : ℝ) ^ (j+1))
  · have h : Summable (fun j : ℕ => (1/2 : ℝ) ^ j) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    simpa [pow_succ, mul_assoc] using (h.mul_left (K * F.CE)).mul_right (1/2 : ℝ)
  · intro j
    rw [norm_smul, Real.norm_eq_abs]
    have hb := (hgraph j).trans (mul_le_mul_of_nonneg_left (F.energy j) hK.le)
    calc
      |a j| * ‖H01_test Ω (F.source j)‖ ≤ 1 * ‖H01_test Ω (F.source j)‖ :=
        mul_le_mul_of_nonneg_right (ha j) (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; simpa only [mul_assoc] using hb

theorem cross_pairing (i j : ℕ) (hij : i ≠ j) :
    H01_dirichlet Ω (H01_test Ω (F.source i)) (F.dual j) = 0 :=
  dirichlet_cross_zero Ω _ _ (F.host i) (F.host j) (F.disjoint hij)
    (F.sourceGradient i) (F.dualGradient j)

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

theorem value_peak (a : ℕ → ℝ) (j₀ : ℕ) (ha : a j₀ = 1) :
    ∃ x, F.value a x = 1 := by
  obtain ⟨x, hx⟩ := F.sourcePeak j₀
  have hx' : F.source j₀ x ≠ 0 := by rw [hx]; norm_num
  refine ⟨x, ?_⟩
  rw [F.value_at_nonzero a x j₀ hx', ha, hx, one_mul]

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
  F.value_at_zero a F.accumulation F.sourceAtAccumulation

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
    simp [ψ, Finset.sum_apply, smul_eq_mul]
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
      smooth_unit_essential Ω (F.source j₀)
        (fun x => by rw [abs_of_nonneg (F.sourceRange j₀ x).1]; exact (F.sourceRange j₀ x).2)
        (by obtain ⟨x, hx⟩ := F.sourcePeak j₀; exact ⟨x, by rw [hx, abs_one]⟩)
    rw [← hsource]
    apply eLpNorm_mono_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : F.source j₀ x = 0
    · rw [hx, norm_zero]
      exact norm_nonneg _
    · rw [F.value_at_nonzero a x j₀ hx, hunit, one_mul]

theorem input_energy_hasSum (hd : 2 ≤ d) (a : ℕ → ℝ)
    (ha : ∀ j, |a j| ≤ 1) :
    HasSum (fun j : ℕ => (a j) ^ 2 *
      ‖H01_gradient Ω (H01_test Ω (F.source j))‖ ^ 2)
      (‖H01_gradient Ω (F.input a)‖ ^ 2) := by
  have hs := F.summable hd a ha
  have horth (i j : ℕ) (hij : i ≠ j) :
      H01_dirichlet Ω (H01_test Ω (F.source i))
        (H01_test Ω (F.source j)) = 0 :=
    dirichlet_cross_zero Ω _ _ (F.host i) (F.host j) (F.disjoint hij)
      (F.sourceGradient i) (F.sourceGradient j)
  have hpair (j : ℕ) : H01_dirichlet Ω (F.input a)
      (H01_test Ω (F.source j)) = a j *
        H01_dirichlet Ω (H01_test Ω (F.source j)) (H01_test Ω (F.source j)) :=
    fixedSeries_pairing Ω _ _ a hs horth j
  have hterm (j : ℕ) :
      dirichletFunctional Ω (F.input a) (a j • H01_test Ω (F.source j)) =
        (a j) ^ 2 * ‖H01_gradient Ω (H01_test Ω (F.source j))‖ ^ 2 := by
    rw [map_smul, smul_eq_mul, dirichletFunctional_apply]
    have hsymm : H01_dirichlet Ω (H01_test Ω (F.source j)) (F.input a) =
        H01_dirichlet Ω (F.input a) (H01_test Ω (F.source j)) :=
      real_inner_comm _ _
    rw [hsymm, hpair, H01_dirichlet_self_eq_norm_gradient_sq]
    ring
  have hsum := (dirichletFunctional Ω (F.input a)).hasSum hs.hasSum
  change HasSum (fun j => dirichletFunctional Ω (F.input a)
      (a j • H01_test Ω (F.source j)))
      (dirichletFunctional Ω (F.input a) (F.input a)) at hsum
  simpa only [hterm, dirichletFunctional_apply,
    H01_dirichlet_self_eq_norm_gradient_sq] using hsum

theorem input_sharp_energy (hd : 2 ≤ d) (a : ℕ → ℝ)
    (ha : ∀ j, |a j| ≤ 1) :
    ‖H01_gradient Ω (F.input a)‖ ^ 2 ≤
      F.CE ^ 2 * ∑' j : ℕ, (a j) ^ 2 * (1/4 : ℝ) ^ (j+1) ∧
    ‖H01_gradient Ω (F.input a)‖ ≤ F.CE / Real.sqrt 3 := by
  have hgeo0 : HasSum (fun j : ℕ => (1/4 : ℝ) ^ j) ((1-(1/4 : ℝ))⁻¹) :=
    hasSum_geometric_of_norm_lt_one (by norm_num)
  have hgeo : HasSum (fun j : ℕ => (1/4 : ℝ) ^ (j+1)) (1/3 : ℝ) := by
    convert! hgeo0.mul_right (1/4 : ℝ) using 1 <;> norm_num [pow_succ]
  have hasq (j : ℕ) : (a j) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      (sq_le_sq₀ (abs_nonneg (a j)) (show (0 : ℝ) ≤ 1 by norm_num)).mpr (ha j)
  have hweight_nonneg (j : ℕ) : 0 ≤ (a j) ^ 2 * (1/4 : ℝ) ^ (j+1) :=
    mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)
  have hweight_le (j : ℕ) :
      (a j) ^ 2 * (1/4 : ℝ) ^ (j+1) ≤ (1/4 : ℝ) ^ (j+1) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (hasq j) (pow_nonneg (show (0 : ℝ) ≤ 1/4 by norm_num) _)
  have hw : Summable (fun j : ℕ => (a j) ^ 2 * (1/4 : ℝ) ^ (j+1)) := by
    apply Summable.of_norm_bounded hgeo.summable
    intro j
    rw [Real.norm_eq_abs, abs_of_nonneg (hweight_nonneg j)]
    exact hweight_le j
  have henergy := F.input_energy_hasSum hd a ha
  have hsquare (j : ℕ) :
      ‖H01_gradient Ω (H01_test Ω (F.source j))‖ ^ 2 ≤
        F.CE ^ 2 * (1/4 : ℝ) ^ (j+1) := by
    have hp : ((1/2 : ℝ) ^ (j+1)) ^ 2 = (1/4 : ℝ) ^ (j+1) := by
      rw [pow_two, ← mul_pow]
      norm_num
    have hb := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg F.CE_nonneg (pow_nonneg (show (0 : ℝ) ≤ 1/2 by norm_num) _))).mpr
        (F.energy j)
    simpa only [mul_pow, hp] using hb
  have hsharp : ‖H01_gradient Ω (F.input a)‖ ^ 2 ≤
      F.CE ^ 2 * ∑' j : ℕ, (a j) ^ 2 * (1/4 : ℝ) ^ (j+1) := by
    calc
      ‖H01_gradient Ω (F.input a)‖ ^ 2 =
          ∑' j : ℕ, (a j) ^ 2 * ‖H01_gradient Ω (H01_test Ω (F.source j))‖ ^ 2 :=
        henergy.tsum_eq.symm
      _ ≤ ∑' j : ℕ, F.CE ^ 2 * ((a j) ^ 2 * (1/4 : ℝ) ^ (j+1)) := by
        apply Summable.tsum_le_tsum _ henergy.summable (hw.mul_left (F.CE ^ 2))
        intro j
        simpa only [mul_left_comm, mul_assoc] using
          mul_le_mul_of_nonneg_left (hsquare j) (sq_nonneg (a j))
      _ = F.CE ^ 2 * ∑' j : ℕ, (a j) ^ 2 * (1/4 : ℝ) ^ (j+1) :=
        by rw [tsum_mul_left]
  refine ⟨hsharp, ?_⟩
  have hwtotal : (∑' j : ℕ, (a j) ^ 2 * (1/4 : ℝ) ^ (j+1)) ≤ 1/3 := by
    rw [← hgeo.tsum_eq]
    exact Summable.tsum_le_tsum hweight_le hw hgeo.summable
  have htotal : ‖H01_gradient Ω (F.input a)‖ ^ 2 ≤ F.CE ^ 2 / 3 := by
    calc
      ‖H01_gradient Ω (F.input a)‖ ^ 2 ≤
          F.CE ^ 2 * ∑' j : ℕ, (a j) ^ 2 * (1/4 : ℝ) ^ (j+1) := hsharp
      _ ≤ F.CE ^ 2 * (1/3 : ℝ) := mul_le_mul_of_nonneg_left hwtotal (sq_nonneg _)
      _ = F.CE ^ 2 / 3 := by ring
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg F.CE_nonneg hsqrt.le)).mp
  simpa only [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)] using htotal

theorem input_pairing (hd : 2 ≤ d) (a : ℕ → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (j : ℕ) : H01_dirichlet Ω (F.input a) (F.dual j) =
      a j * H01_dirichlet Ω (H01_test Ω (F.source j)) (F.dual j) :=
  fixedSeries_pairing Ω _ (fun j => (F.dual j : H01 Ω)) a
    (F.summable hd a ha) F.cross_pairing j

theorem input_growth (hd : 2 ≤ d) (a : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (j : ℕ) :
    physicalEssentialSup Ω
      ((F.stage j).ambientOperator Ω (F.inner j) hd (F.input a)) ≠ ⊤ ∧
    a j * (F.c * F.γ ^ (j+1)) / F.reaction ≤
      (physicalEssentialSup Ω
        ((F.stage j).ambientOperator Ω (F.inner j) hd (F.input a))).toReal := by
  have habs : ∀ i, |a i| ≤ 1 := fun i => by rw [abs_of_nonneg (ha i).1]; exact (ha i).2
  exact fixedSeries_reaction_growth Ω
    (fun i => H01_test Ω (F.source i)) (fun i => (F.dual i : H01 Ω)) a
    (F.summable hd a habs) F.cross_pairing (fun i => (ha i).1)
    F.c F.γ F.reaction F.reaction_pos
    (fun i => (F.stage i).ambientSpace Ω (F.inner i))
    (fun i => (F.stage i).ambientOperator Ω (F.inner i) hd)
    (fun i => (F.stage i).trial.ambientRitz_mem Ω (F.inner i) hd)
    (fun i => (F.stage i).trial.ambientRitz_variational Ω (F.inner i) hd)
    (fun i => (F.stage i).trial.ambientSupFinite Ω (F.inner i))
    (fun i => (F.dual i).property) F.fullReaction F.signal j

theorem value_smooth_off (a : ℕ → ℝ) (x : E d) (hx : x ≠ F.accumulation) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) (F.value a) x := by
  classical
  obtain ⟨U, hU, hxU, hfinite⟩ := F.locallyFiniteOff x hx
  let s : Finset ℕ := hfinite.toFinset
  have hlocal (y : E d) (hy : y ∈ U) :
      F.value a y = ∑ j ∈ s, a j * F.source j y := by
    by_cases h : ∃ j, F.source j y ≠ 0
    · obtain ⟨j, hj⟩ := h
      have hjs : j ∈ s := hfinite.mem_toFinset.mpr ⟨y, hy, hj⟩
      rw [F.value_at_nonzero a y j hj]
      symm
      apply Finset.sum_eq_single j
      · intro i hi hij
        rw [F.source_zero_of_other y j hj i hij, mul_zero]
      · intro hjnot
        exact (hjnot hjs).elim
    · have hz : ∀ j, F.source j y = 0 := by simpa using h
      simp [F.value_at_zero a y hz, hz]
  have hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : E d => ∑ j ∈ s, a j * F.source j y) := by
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun _ : E d => (0 : ℝ)))
    | @insert j s hj ih =>
      have hc : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y : E d => a j * F.source j y) :=
        contDiff_const.mul (F.source j).contDiff
      simpa only [Finset.sum_insert hj] using hc.add ih
  apply hsmooth.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hxU] with y hy
  exact hlocal y hy

theorem value_continuous (a : ℕ → ℝ) (ha : ∀ j, |a j| ≤ 1)
    (hzero : Tendsto a atTop (𝓝 0)) : Continuous (F.value a) := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x F.accumulation with rfl | hx
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have habs : Tendsto (fun j => |a j|) atTop (𝓝 (0 : ℝ)) := by
      simpa using hzero.abs
    obtain ⟨N, hN⟩ := eventually_atTop.mp (habs.eventually (gt_mem_nhds hε))
    let g : E d → ℝ := fun y => ∑ j ∈ Finset.range N, |a j * F.source j y|
    have hfinite : ∀ s : Finset ℕ,
        Continuous (fun y : E d => ∑ j ∈ s, |a j * F.source j y|) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : E d => (0 : ℝ)))
      | @insert j s hj ih =>
        have hc : Continuous (fun y : E d => |a j * F.source j y|) :=
          (continuous_const.mul (F.source j).contDiff.continuous).abs
        simpa only [Finset.sum_insert hj] using! hc.add ih
    have hg : Continuous g := hfinite (Finset.range N)
    have hgp : g F.accumulation = 0 := by simp [g, F.sourceAtAccumulation]
    have ht : Tendsto g (𝓝 F.accumulation) (𝓝 (0 : ℝ)) := by
      rw [← hgp]
      exact hg.continuousAt
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with y hy
    rw [F.value_at_accumulation a, Real.dist_eq, sub_zero]
    by_cases h : ∃ j, F.source j y ≠ 0
    · obtain ⟨j, hj⟩ := h
      rw [F.value_at_nonzero a y j hj]
      by_cases hjN : j < N
      · have hsingle : |a j * F.source j y| ≤ g y :=
          Finset.single_le_sum (fun i hi => abs_nonneg (a i * F.source i y))
            (Finset.mem_range.mpr hjN)
        exact hsingle.trans_lt hy
      · calc
          |a j * F.source j y| = |a j| * F.source j y := by
            rw [abs_mul, abs_of_nonneg (F.sourceRange j y).1]
          _ ≤ |a j| * 1 :=
            mul_le_mul_of_nonneg_left (F.sourceRange j y).2 (abs_nonneg _)
          _ < ε := by simpa only [mul_one] using hN j (Nat.le_of_not_gt hjN)
    · have hz : ∀ j, F.source j y = 0 := by simpa using h
      simpa [F.value_at_zero a y hz] using hε
  · exact (F.value_smooth_off a x hx).continuousAt

/-- I01 stays on the already chosen family and every original index. -/
theorem bounded_input_on_chosen_family (hd : 2 ≤ d) :
    physicalEssentialSup Ω (F.input (fun _ => 1)) = 1 ∧
    (∀ x, 0 ≤ F.value (fun _ => 1) x) ∧
    ‖H01_gradient Ω (F.input (fun _ => 1))‖ ≤ F.CE / Real.sqrt 3 ∧
    ∀ j, (F.c * F.γ ^ (j+1)) / F.reaction ≤
      (physicalEssentialSup Ω ((F.stage j).ambientOperator Ω (F.inner j) hd
        (F.input (fun _ => 1)))).toReal := by
  refine ⟨F.input_unit hd (fun _ => 1) (by intro j; norm_num) 0 rfl,
    (fun x => (F.value_range (fun _ => 1) (by intro j; norm_num) x).1),
    (F.input_sharp_energy hd (fun _ => 1) (by intro j; norm_num)).2, ?_⟩
  intro j
  simpa only [one_mul] using (F.input_growth hd (fun _ => 1) (by intro i; norm_num) j).2

end DisjointPhysicalFamily

def continuousCoefficient (j : ℕ) : ℝ := 1 / (j+1 : ℝ)

theorem continuousCoefficient_tendsto :
    Tendsto continuousCoefficient atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

theorem continuousCoefficient_range (j : ℕ) :
    0 ≤ continuousCoefficient j ∧ continuousCoefficient j ≤ 1 := by
  unfold continuousCoefficient
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity : (0 : ℝ) < j+1)).mpr
    linarith

/-- I02's source rate is γ^J/J before any slower-base comparison or
linear reindexing. Those are different subsequent lemmas. -/
theorem continuous_input_same_index_growth {Ω : TopologicalSpace.Opens (E d)}
    {k : ℕ} (F : DisjointPhysicalFamily Ω k) (hd : 2 ≤ d) (j : ℕ) :
    (F.c / F.reaction) * F.γ ^ (j+1) / (j+1 : ℝ) ≤
      (physicalEssentialSup Ω ((F.stage j).ambientOperator Ω (F.inner j) hd
        (F.input continuousCoefficient))).toReal := by
  have h := (F.input_growth hd continuousCoefficient continuousCoefficient_range j).2
  convert h using 1 <;> unfold continuousCoefficient <;> ring

theorem continuous_input_on_chosen_family {Ω : TopologicalSpace.Opens (E d)}
    {k : ℕ} (F : DisjointPhysicalFamily Ω k) (hd : 2 ≤ d) :
    Continuous (F.value continuousCoefficient) ∧
    physicalEssentialSup Ω (F.input continuousCoefficient) = 1 ∧
    ‖H01_gradient Ω (F.input continuousCoefficient)‖ ≤ F.CE / Real.sqrt 3 := by
  have habs (j : ℕ) : |continuousCoefficient j| ≤ 1 := by
    rw [abs_of_nonneg (continuousCoefficient_range j).1]
    exact (continuousCoefficient_range j).2
  exact ⟨F.value_continuous continuousCoefficient habs continuousCoefficient_tendsto,
    F.input_unit hd continuousCoefficient continuousCoefficient_range 0 (by norm_num [continuousCoefficient]),
    (F.input_sharp_energy hd continuousCoefficient habs).2⟩

end RitzPk.Completion.Inputs
