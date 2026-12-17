import RitzMain.Analysis.LipschitzWeakGradient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
The actual ambient L2 function-gradient graph and its closed weak constraints.

Smooth compactly supported tests are embedded using their actual values and
Euclidean gradients. The weak-gradient constraints are tested on the WHOLE
ambient Euclidean space, including for pairs constructed from tests supported
in a smaller open set. Each constraint is a continuous linear functional on
the product of the two genuine Lebesgue L2 spaces. Their common kernel is
closed, and its definition is equivalent to the literal integral identity.
No domain regularity, mesh, Sobolev-completion or Ritz premise is used.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set
open scoped Distributions NNReal ENNReal

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev FunctionL2 (d : ℕ) : Type := Lp ℝ 2 (volume : Measure (E d))
abbrev GradientL2 (d : ℕ) : Type := Lp (E d) 2 (volume : Measure (E d))
abbrev GraphL2 (d : ℕ) := FunctionL2 d × GradientL2 d

variable {d : ℕ}

theorem test_memLp_value (Ω : TopologicalSpace.Opens (E d)) (φ : TestFunction Ω ℝ ⊤) :
    MemLp φ 2 (volume : Measure (E d)) :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

theorem test_memLp_gradient (Ω : TopologicalSpace.Opens (E d)) (φ : TestFunction Ω ℝ ⊤) :
    MemLp (gradient φ) 2 (volume : Measure (E d)) := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  exact WeakGradient.compact_lipschitz_memLp_gradient hC φ.hasCompactSupport 2

theorem test_memLp_directional (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (v : E d) :
    MemLp (fun x => fderiv ℝ φ x v) 2 (volume : Measure (E d)) := by
  have hm : MemLp (fun x => inner ℝ (gradient φ x) v) 2 (volume : Measure (E d)) :=
    (test_memLp_gradient Ω φ).inner_const v
  exact (memLp_congr_ae (Filter.Eventually.of_forall (fun _ => inner_gradient_left))).mp hm

theorem test_memLp_vector (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (v : E d) :
    MemLp (fun x => φ x • v) 2 (volume : Measure (E d)) := by
  apply (φ.continuous.smul continuous_const).memLp_of_hasCompactSupport
  exact φ.hasCompactSupport.smul_right

def testValueL2 (Ω : TopologicalSpace.Opens (E d)) (φ : TestFunction Ω ℝ ⊤) : FunctionL2 d :=
  (test_memLp_value Ω φ).toLp φ

def testGradientL2 (Ω : TopologicalSpace.Opens (E d)) (φ : TestFunction Ω ℝ ⊤) : GradientL2 d :=
  (test_memLp_gradient Ω φ).toLp (gradient φ)

def testDirectionalL2 (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (v : E d) : FunctionL2 d :=
  (test_memLp_directional Ω φ v).toLp (fun x => fderiv ℝ φ x v)

def testVectorL2 (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (v : E d) : GradientL2 d :=
  (test_memLp_vector Ω φ v).toLp (fun x => φ x • v)

theorem testValueL2_ae (Ω : TopologicalSpace.Opens (E d)) (φ : TestFunction Ω ℝ ⊤) :
    (testValueL2 Ω φ : E d → ℝ) =ᵐ[volume] φ := MemLp.coeFn_toLp _

theorem testGradientL2_ae (Ω : TopologicalSpace.Opens (E d)) (φ : TestFunction Ω ℝ ⊤) :
    (testGradientL2 Ω φ : E d → E d) =ᵐ[volume] gradient φ := MemLp.coeFn_toLp _

theorem testDirectionalL2_ae (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (v : E d) :
    (testDirectionalL2 Ω φ v : E d → ℝ) =ᵐ[volume] (fun x => fderiv ℝ φ x v) :=
  MemLp.coeFn_toLp _

theorem testVectorL2_ae (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (v : E d) :
    (testVectorL2 Ω φ v : E d → E d) =ᵐ[volume] (fun x => φ x • v) :=
  MemLp.coeFn_toLp _

/-- The actual smooth test and its actual gradient, as a linear ambient L2 pair. -/
def testPairLinear (Ω : TopologicalSpace.Opens (E d)) :
    TestFunction Ω ℝ ⊤ →ₗ[ℝ] GraphL2 d where
  toFun φ := (testValueL2 Ω φ, testGradientL2 Ω φ)
  map_add' φ ψ := by
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [testValueL2_ae Ω (φ + ψ), testValueL2_ae Ω φ, testValueL2_ae Ω ψ,
        Lp.coeFn_add (testValueL2 Ω φ) (testValueL2 Ω ψ)] with x hsum hφ hψ hadd
      change testValueL2 Ω (φ + ψ) x = (testValueL2 Ω φ + testValueL2 Ω ψ) x
      rw [hsum, hadd]
      change (φ + ψ) x = testValueL2 Ω φ x + testValueL2 Ω ψ x
      rw [hφ, hψ]
      rfl
    · apply Lp.ext
      filter_upwards [testGradientL2_ae Ω (φ + ψ), testGradientL2_ae Ω φ, testGradientL2_ae Ω ψ,
        Lp.coeFn_add (testGradientL2 Ω φ) (testGradientL2 Ω ψ)] with x hsum hφ hψ hadd
      change testGradientL2 Ω (φ + ψ) x = (testGradientL2 Ω φ + testGradientL2 Ω ψ) x
      rw [hsum, hadd]
      change gradient (fun y => φ y + ψ y) x = testGradientL2 Ω φ x + testGradientL2 Ω ψ x
      rw [hφ, hψ]
      unfold gradient
      rw [fderiv_fun_add (φ.contDiff.differentiable (by simp)).differentiableAt
        (ψ.contDiff.differentiable (by simp)).differentiableAt, map_add]
  map_smul' c φ := by
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [testValueL2_ae Ω (c • φ), testValueL2_ae Ω φ,
        Lp.coeFn_smul c (testValueL2 Ω φ)] with x hsum hφ hsmul
      change testValueL2 Ω (c • φ) x = (c • testValueL2 Ω φ) x
      rw [hsum, hsmul]
      change (c • φ) x = c • testValueL2 Ω φ x
      rw [hφ]
      rfl
    · apply Lp.ext
      filter_upwards [testGradientL2_ae Ω (c • φ), testGradientL2_ae Ω φ,
        Lp.coeFn_smul c (testGradientL2 Ω φ)] with x hsum hφ hsmul
      change testGradientL2 Ω (c • φ) x = (c • testGradientL2 Ω φ) x
      rw [hsum, hsmul]
      change gradient (fun y => c • φ y) x = c • testGradientL2 Ω φ x
      rw [hφ]
      unfold gradient
      rw [fderiv_fun_const_smul (φ.contDiff.differentiable (by simp)).differentiableAt c, map_smul]

theorem testPairLinear_value_ae (Ω : TopologicalSpace.Opens (E d)) (φ : TestFunction Ω ℝ ⊤) :
    ((testPairLinear Ω φ).1 : E d → ℝ) =ᵐ[volume] φ := testValueL2_ae Ω φ

theorem testPairLinear_gradient_ae (Ω : TopologicalSpace.Opens (E d)) (φ : TestFunction Ω ℝ ⊤) :
    ((testPairLinear Ω φ).2 : E d → E d) =ᵐ[volume] gradient φ := testGradientL2_ae Ω φ

theorem testPairLinear_zero_ae_compl (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) :
    ∀ᵐ x ∂(volume : Measure (E d)), x ∉ (Ω : Set (E d)) →
      (testPairLinear Ω φ).1 x = 0 ∧ (testPairLinear Ω φ).2 x = 0 := by
  filter_upwards [testPairLinear_value_ae Ω φ, testPairLinear_gradient_ae Ω φ] with x hφ hg
  intro hx
  have hxt : x ∉ tsupport φ := fun h => hx (φ.tsupport_subset h)
  rw [hφ, hg, image_eq_zero_of_notMem_tsupport hxt]
  refine ⟨rfl, ?_⟩
  unfold gradient
  rw [fderiv_of_notMem_tsupport ℝ hxt, map_zero]

/-- One global weak-gradient equation as a continuous linear functional. -/
def weakGradientConstraint
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤) (v : E d) :
    GraphL2 d →L[ℝ] ℝ :=
  (innerSL ℝ (testDirectionalL2 ⊤ φ v)).comp
      (ContinuousLinearMap.fst ℝ (FunctionL2 d) (GradientL2 d)) +
    (innerSL ℝ (testVectorL2 ⊤ φ v)).comp
      (ContinuousLinearMap.snd ℝ (FunctionL2 d) (GradientL2 d))

theorem weakGradientConstraint_apply
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤) (v : E d) (q : GraphL2 d) :
    weakGradientConstraint φ v q =
      inner ℝ (testDirectionalL2 ⊤ φ v) q.1 + inner ℝ (testVectorL2 ⊤ φ v) q.2 := rfl

theorem weakGradientConstraint_eq_integrals
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤) (v : E d) (q : GraphL2 d) :
    weakGradientConstraint φ v q =
      (∫ x : E d, q.1 x * fderiv ℝ φ x v) + (∫ x : E d, inner ℝ (q.2 x) v * φ x) := by
  change (∫ x : E d, inner ℝ (testDirectionalL2 ⊤ φ v x) (q.1 x)) +
    (∫ x : E d, inner ℝ (testVectorL2 ⊤ φ v x) (q.2 x)) = _
  congr 1
  · apply integral_congr_ae
    filter_upwards [testDirectionalL2_ae ⊤ φ v] with x hx
    simp only [hx, RCLike.inner_apply, conj_trivial]
  · apply integral_congr_ae
    filter_upwards [testVectorL2_ae ⊤ φ v] with x hx
    rw [hx, real_inner_smul_left, real_inner_comm v (q.2 x)]
    ring

theorem weakGradient_left_integrable
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤) (v : E d) (q : GraphL2 d) :
    Integrable (fun x : E d => q.1 x * fderiv ℝ φ x v) volume := by
  apply (L2.integrable_inner (𝕜 := ℝ) (testDirectionalL2 ⊤ φ v) q.1).congr
  filter_upwards [testDirectionalL2_ae ⊤ φ v] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial]

theorem weakGradient_right_integrable
    (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤) (v : E d) (q : GraphL2 d) :
    Integrable (fun x : E d => inner ℝ (q.2 x) v * φ x) volume := by
  apply (L2.integrable_inner (𝕜 := ℝ) (testVectorL2 ⊤ φ v) q.2).congr
  filter_upwards [testVectorL2_ae ⊤ φ v] with x hx
  rw [hx, real_inner_smul_left, real_inner_comm v (q.2 x)]
  ring

def HasWeakGradientL2 (q : GraphL2 d) : Prop :=
  ∀ (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤) (v : E d),
    weakGradientConstraint φ v q = 0

theorem hasWeakGradientL2_iff_integral (q : GraphL2 d) :
    HasWeakGradientL2 q ↔
      ∀ (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤) (v : E d),
        (∫ x : E d, q.1 x * fderiv ℝ φ x v) = -(∫ x : E d, inner ℝ (q.2 x) v * φ x) := by
  constructor
  · intro h φ v
    have heq := h φ v
    rw [weakGradientConstraint_eq_integrals] at heq
    linarith
  · intro h φ v
    rw [weakGradientConstraint_eq_integrals, h φ v]
    ring

theorem isClosed_hasWeakGradientL2 : IsClosed {q : GraphL2 d | HasWeakGradientL2 q} := by
  have heq : {q : GraphL2 d | HasWeakGradientL2 q} =
      ⋂ (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤),
        ⋂ (v : E d), {q : GraphL2 d | weakGradientConstraint φ v q = 0} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter, HasWeakGradientL2]
  rw [heq]
  exact isClosed_iInter fun φ => isClosed_iInter fun v =>
    isClosed_eq (weakGradientConstraint φ v).continuous continuous_const

def weakGradientGraph : Submodule ℝ (GraphL2 d) :=
  ⨅ (φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤),
    ⨅ (v : E d), LinearMap.ker (weakGradientConstraint φ v).toLinearMap

theorem mem_weakGradientGraph (q : GraphL2 d) : q ∈ weakGradientGraph ↔ HasWeakGradientL2 q := by
  simp only [weakGradientGraph, Submodule.mem_iInf, LinearMap.mem_ker, HasWeakGradientL2,
    ContinuousLinearMap.coe_coe]

theorem isClosed_weakGradientGraph : IsClosed (weakGradientGraph (d := d) : Set (GraphL2 d)) := by
  have heq : (weakGradientGraph (d := d) : Set (GraphL2 d)) = {q : GraphL2 d | HasWeakGradientL2 q} := by
    ext q
    exact mem_weakGradientGraph q
  rw [heq]
  exact isClosed_hasWeakGradientL2

/-- The actual smooth function-gradient pair satisfies every GLOBAL test
identity, even when its own compact support is confined to a smaller Ω. -/
theorem testPairLinear_hasWeakGradientL2 (Ω : TopologicalSpace.Opens (E d))
    (ψ : TestFunction Ω ℝ ⊤) : HasWeakGradientL2 (testPairLinear Ω ψ) := by
  rw [hasWeakGradientL2_iff_integral]
  intro φ v
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    ψ.hasCompactSupport ψ.contDiff (by simp)
  calc
    (∫ x : E d, (testPairLinear Ω ψ).1 x * fderiv ℝ φ x v) =
        ∫ x : E d, ψ x * fderiv ℝ φ x v := by
      apply integral_congr_ae
      filter_upwards [testPairLinear_value_ae Ω ψ] with x hx
      rw [hx]
    _ = -(∫ x : E d, inner ℝ (gradient ψ x) v * φ x) :=
      WeakGradient.integral_gradient_test hC ⊤ φ v
    _ = -(∫ x : E d, inner ℝ ((testPairLinear Ω ψ).2 x) v * φ x) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [testPairLinear_gradient_ae Ω ψ] with x hx
      rw [hx]

theorem functionL2_locallyIntegrable (u : FunctionL2 d) : LocallyIntegrable u volume :=
  (Lp.memLp u).locallyIntegrable (by norm_num)

theorem gradientL2_locallyIntegrable (G : GradientL2 d) : LocallyIntegrable G volume :=
  (Lp.memLp G).locallyIntegrable (by norm_num)

/-- A genuine weak gradient is unique as an L2 almost-everywhere class.
The vector-valued fundamental lemma avoids any pointwise representative
choice or finite coordinate exceptional-set argument. -/
theorem weakGradient_unique {q r : GraphL2 d} (hq : HasWeakGradientL2 q)
    (hr : HasWeakGradientL2 r) (hvalue : q.1 = r.1) : q.2 = r.2 := by
  apply Lp.ext
  apply ae_eq_of_integral_contDiff_smul_eq
    (gradientL2_locallyIntegrable q.2) (gradientL2_locallyIntegrable r.2)
  intro f hf hs
  let φ : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤ :=
    ⟨f, hf, hs, by intro x hx; trivial⟩
  have hqint : Integrable (fun x => f x • q.2 x) volume :=
    (gradientL2_locallyIntegrable q.2).integrable_smul_left_of_hasCompactSupport hf.continuous hs
  have hrint : Integrable (fun x => f x • r.2 x) volume :=
    (gradientL2_locallyIntegrable r.2).integrable_smul_left_of_hasCompactSupport hf.continuous hs
  apply ext_inner_left ℝ
  intro v
  rw [← integral_inner hqint v, ← integral_inner hrint v]
  have hqweak := (hasWeakGradientL2_iff_integral q).mp hq φ v
  have hrweak := (hasWeakGradientL2_iff_integral r).mp hr φ v
  rw [hvalue] at hqweak
  change (∫ x : E d, r.1 x * fderiv ℝ f x v) =
    -(∫ x : E d, inner ℝ (q.2 x) v * f x) at hqweak
  change (∫ x : E d, r.1 x * fderiv ℝ f x v) =
    -(∫ x : E d, inner ℝ (r.2 x) v * f x) at hrweak
  have hgrad : (∫ x : E d, inner ℝ (q.2 x) v * f x) =
      (∫ x : E d, inner ℝ (r.2 x) v * f x) := by linarith
  simpa only [real_inner_smul_right, real_inner_comm v, mul_comm] using hgrad

theorem weakGradientPair_eq_of_value_eq {q r : GraphL2 d} (hq : HasWeakGradientL2 q)
    (hr : HasWeakGradientL2 r) (hvalue : q.1 = r.1) : q = r :=
  Prod.ext hvalue (weakGradient_unique hq hr hvalue)

end RitzMain.Analysis.Sobolev
