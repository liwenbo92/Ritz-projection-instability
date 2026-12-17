import RitzMain.Analysis.L2WeakGradient
import RitzMain.Analysis.LpZeroExtension
import RitzMain.Analysis.BoundedDomainPoincare
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Sequences

/-!
H₀¹ as the actual H¹ closure of smooth tests, represented by the ambient
L² function/weak-gradient graph of their zero extensions. The product norm
is the maximum of the two L² norms; its topology is the H¹ topology.
The space is NOT defined as all weakly differentiable functions vanishing
almost everywhere outside Ω: that weaker condition loses slit boundaries.
No regularity, convexity, connectedness or nodal welding is imposed on Ω.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set Filter
open scoped Distributions ENNReal Topology

variable {d : ℕ}

/-- The genuine closure of actual smooth compactly supported tests and
their actual Euclidean gradients in the two L² norms. -/
def H01 (Ω : TopologicalSpace.Opens (E d)) : Submodule ℝ (GraphL2 d) :=
  (LinearMap.range (testPairLinear Ω)).topologicalClosure

theorem H01_isClosed (Ω : TopologicalSpace.Opens (E d)) :
    IsClosed (H01 Ω : Set (GraphL2 d)) :=
  Submodule.isClosed_topologicalClosure _

theorem testPairLinear_mem_H01 (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) : testPairLinear Ω φ ∈ H01 Ω :=
  (LinearMap.range (testPairLinear Ω)).le_topologicalClosure ⟨φ, rfl⟩

/-- Membership retains an actual smooth approximating sequence; no
boundary trace or approximation theorem is introduced as an input. -/
theorem mem_H01_iff_test_sequence (Ω : TopologicalSpace.Opens (E d)) (q : GraphL2 d) :
    q ∈ H01 Ω ↔ ∃ φ : ℕ → TestFunction Ω ℝ ⊤,
      Tendsto (fun n => testPairLinear Ω (φ n)) atTop (𝓝 q) := by
  change q ∈ closure (Set.range (testPairLinear Ω)) ↔ _
  rw [mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨u, hu, ht⟩
    choose φ hφ using hu
    refine ⟨φ, ?_⟩
    simpa only [hφ] using ht
  · rintro ⟨φ, ht⟩
    exact ⟨fun n => testPairLinear Ω (φ n), fun n => ⟨φ n, rfl⟩, ht⟩

theorem H01_hasWeakGradientL2 (Ω : TopologicalSpace.Opens (E d))
    {q : GraphL2 d} (hq : q ∈ H01 Ω) : HasWeakGradientL2 q := by
  have hsub : Set.range (testPairLinear Ω) ⊆ {q | HasWeakGradientL2 q} := by
    rintro q ⟨φ, rfl⟩
    exact testPairLinear_hasWeakGradientL2 Ω φ
  exact (isClosed_hasWeakGradientL2.closure_subset_iff.mpr hsub) hq

/-- Both the function and its actual weak gradient vanish outside Ω.
This is a consequence of the test closure, not its definition. -/
theorem H01_zero_outside (Ω : TopologicalSpace.Opens (E d))
    {q : GraphL2 d} (hq : q ∈ H01 Ω) :
    (∀ᵐ x ∂volume, x ∉ (Ω : Set (E d)) → q.1 x = 0) ∧
    (∀ᵐ x ∂volume, x ∉ (Ω : Set (E d)) → q.2 x = 0) := by
  have hfst : IsClosed {q : GraphL2 d |
      ∀ᵐ x ∂volume, x ∉ (Ω : Set (E d)) → q.1 x = 0} :=
    (isClosed_L2_zero_outside (Ω : Set (E d)) Ω.isOpen.measurableSet).preimage continuous_fst
  have hsnd : IsClosed {q : GraphL2 d |
      ∀ᵐ x ∂volume, x ∉ (Ω : Set (E d)) → q.2 x = 0} :=
    (isClosed_L2_zero_outside (Ω : Set (E d)) Ω.isOpen.measurableSet).preimage continuous_snd
  constructor
  · apply (hfst.closure_subset_iff.mpr ?_) hq
    rintro q ⟨φ, rfl⟩
    filter_upwards [testPairLinear_zero_ae_compl Ω φ] with x hx hxs
    exact (hx hxs).1
  · apply (hsnd.closure_subset_iff.mpr ?_) hq
    rintro q ⟨φ, rfl⟩
    filter_upwards [testPairLinear_zero_ae_compl Ω φ] with x hx hxs
    exact (hx hxs).2

/-- The represented function and gradient are genuine L² classes. -/
def H01_value (Ω : TopologicalSpace.Opens (E d)) : H01 Ω →L[ℝ] FunctionL2 d :=
  (ContinuousLinearMap.fst ℝ (FunctionL2 d) (GradientL2 d)).comp (H01 Ω).subtypeL

def H01_gradient (Ω : TopologicalSpace.Opens (E d)) : H01 Ω →L[ℝ] GradientL2 d :=
  (ContinuousLinearMap.snd ℝ (FunctionL2 d) (GradientL2 d)).comp (H01 Ω).subtypeL

theorem H01_value_apply (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω) :
    H01_value Ω u = (u : GraphL2 d).1 := rfl

theorem H01_gradient_apply (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω) :
    H01_gradient Ω u = (u : GraphL2 d).2 := rfl

/-- Equality of the actual function classes determines their weak gradients.
Thus this graph construction represents scalar Sobolev classes faithfully. -/
theorem H01_value_injective (Ω : TopologicalSpace.Opens (E d)) :
    Function.Injective (H01_value Ω) := by
  intro u v huv
  apply Subtype.ext
  exact weakGradientPair_eq_of_value_eq (H01_hasWeakGradientL2 Ω u.property)
    (H01_hasWeakGradientL2 Ω v.property) huv

theorem H01_mono {Ω U : TopologicalSpace.Opens (E d)} (h : Ω ≤ U) : H01 Ω ≤ H01 U := by
  apply Submodule.topologicalClosure_mono
  rintro q ⟨φ, rfl⟩
  let ψ : TestFunction U ℝ ⊤ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans h⟩
  refine ⟨ψ, ?_⟩
  apply Prod.ext
  · apply Lp.ext
    exact (testPairLinear_value_ae U ψ).trans (testPairLinear_value_ae Ω φ).symm
  · apply Lp.ext
    exact (testPairLinear_gradient_ae U ψ).trans (testPairLinear_gradient_ae Ω φ).symm

/-- On the ambient zero-extended representation, domain inclusion is an
isometry. The intrinsic restriction/extension equivalence is proved separately. -/
def H01_inclusion {Ω U : TopologicalSpace.Opens (E d)} (h : Ω ≤ U) :
    H01 Ω →ₗᵢ[ℝ] H01 U where
  toFun u := ⟨u, H01_mono h u.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

theorem H01_inclusion_value {Ω U : TopologicalSpace.Opens (E d)} (h : Ω ≤ U)
    (u : H01 Ω) : H01_value U (H01_inclusion h u) = H01_value Ω u := rfl

theorem H01_inclusion_gradient {Ω U : TopologicalSpace.Opens (E d)} (h : Ω ≤ U)
    (u : H01 Ω) : H01_gradient U (H01_inclusion h u) = H01_gradient Ω u := rfl

/-- The test Poincare inequality passes to the actual H¹ closure. The
positive finite constant depends only on d and the fixed bounded open Ω. -/
theorem exists_H01_poincare (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H01 Ω, ‖H01_value Ω u‖ ≤ C * ‖H01_gradient Ω u‖ := by
  obtain ⟨C, hC, hbound⟩ := Poincare.exists_test_eLpNorm_gradient_poincare hd Ω hΩ
  refine ⟨C, by exact_mod_cast hC, ?_⟩
  have hclosed : IsClosed {q : GraphL2 d | ‖q.1‖ ≤ (C : ℝ) * ‖q.2‖} :=
    isClosed_le (continuous_fst.norm) (continuous_const.mul continuous_snd.norm)
  have hsub : Set.range (testPairLinear Ω) ⊆
      {q : GraphL2 d | ‖q.1‖ ≤ (C : ℝ) * ‖q.2‖} := by
    rintro q ⟨φ, rfl⟩
    have hf := eLpNorm_congr_ae (testPairLinear_value_ae Ω φ) (p := 2)
    have hg := eLpNorm_congr_ae (testPairLinear_gradient_ae Ω φ) (p := 2)
    have htest := (hbound φ).1
    rw [← hf, ← hg] at htest
    have hr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp _).eLpNorm_ne_top) htest
    simpa only [Set.mem_setOf_eq, Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using hr
  intro u
  exact (hclosed.closure_subset_iff.mpr hsub) u.property

/-- The graph norm and the actual L² gradient norm are equivalent on H₀¹
of the bounded open set. No assertion identifies their norms definitionally. -/
theorem exists_H01_gradient_norm_equivalence (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    ∃ K : ℝ, 0 < K ∧ ∀ u : H01 Ω,
      ‖H01_gradient Ω u‖ ≤ ‖u‖ ∧ ‖u‖ ≤ K * ‖H01_gradient Ω u‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_H01_poincare hd Ω hΩ
  refine ⟨C + 1, by positivity, ?_⟩
  intro u
  have hu := hbound u
  change ‖(u : GraphL2 d).1‖ ≤ C * ‖(u : GraphL2 d).2‖ at hu
  change ‖(u : GraphL2 d).2‖ ≤ max ‖(u : GraphL2 d).1‖ ‖(u : GraphL2 d).2‖ ∧
    max ‖(u : GraphL2 d).1‖ ‖(u : GraphL2 d).2‖ ≤ (C + 1) * ‖(u : GraphL2 d).2‖
  refine ⟨le_max_right _ _, max_le ?_ ?_⟩
  · exact hu.trans (by nlinarith [norm_nonneg (u : GraphL2 d).2])
  · nlinarith [norm_nonneg (u : GraphL2 d).2]

theorem H01_gradient_injective (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) : Function.Injective (H01_gradient Ω) := by
  obtain ⟨K, hK, hbound⟩ := exists_H01_gradient_norm_equivalence hd Ω hΩ
  intro u v huv
  have hg : H01_gradient Ω (u - v) = 0 := by simp only [map_sub, huv, sub_self]
  have hn := (hbound (u - v)).2
  rw [hg, norm_zero, mul_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))

end RitzMain.Analysis.Sobolev
