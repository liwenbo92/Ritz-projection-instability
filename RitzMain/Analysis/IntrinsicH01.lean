import RitzMain.Analysis.H01Closure
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.MetricSpace.Isometry

/-!
The intrinsic closure in L²(Ω) × L²(Ω; ℝᵈ) and its actual zero-extension
equivalence with the ambient H₀¹ graph. Both spaces are defined by genuine
Cc∞ test closures. This proves the zero-extension statement without replacing
H₀¹ by a weaker a.e.-support condition on cracked or nonmanifold domains.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set
open scoped Distributions ENNReal

variable {d : ℕ}

abbrev RestrictedGraphL2 (Ω : TopologicalSpace.Opens (E d)) :=
  Lp ℝ 2 (volume.restrict (Ω : Set (E d))) ×
    Lp (E d) 2 (volume.restrict (Ω : Set (E d)))

def restrictGraphL2 (Ω : TopologicalSpace.Opens (E d)) :
    GraphL2 d →L[ℝ] RestrictedGraphL2 Ω :=
  (restrictL2 (Ω : Set (E d))).prodMap (restrictL2 (Ω : Set (E d)))

def zeroExtendGraphL2 (Ω : TopologicalSpace.Opens (E d)) :
    RestrictedGraphL2 Ω →ₗᵢ[ℝ] GraphL2 d where
  toFun q := (zeroExtendL2 (Ω : Set (E d)) Ω.isOpen.measurableSet q.1,
    zeroExtendL2 (Ω : Set (E d)) Ω.isOpen.measurableSet q.2)
  map_add' q r := by ext <;> simp
  map_smul' c q := by ext <;> simp
  norm_map' q := by
    change max ‖zeroExtendL2 (Ω : Set (E d)) Ω.isOpen.measurableSet q.1‖
      ‖zeroExtendL2 (Ω : Set (E d)) Ω.isOpen.measurableSet q.2‖ = max ‖q.1‖ ‖q.2‖
    rw [zeroExtendL2_norm, zeroExtendL2_norm]

theorem restrictGraphL2_zeroExtendGraphL2 (Ω : TopologicalSpace.Opens (E d))
    (q : RestrictedGraphL2 Ω) : restrictGraphL2 Ω (zeroExtendGraphL2 Ω q) = q := by
  apply Prod.ext
  · exact restrictL2_zeroExtendL2 (Ω : Set (E d)) Ω.isOpen.measurableSet q.1
  · exact restrictL2_zeroExtendL2 (Ω : Set (E d)) Ω.isOpen.measurableSet q.2

theorem zeroExtendGraphL2_restrictGraphL2_H01 (Ω : TopologicalSpace.Opens (E d))
    (u : H01 Ω) : zeroExtendGraphL2 Ω (restrictGraphL2 Ω u) = (u : GraphL2 d) := by
  have hzero := H01_zero_outside Ω u.property
  apply Prod.ext
  · exact zeroExtendL2_restrictL2 (Ω : Set (E d)) Ω.isOpen.measurableSet _ hzero.1
  · exact zeroExtendL2_restrictL2 (Ω : Set (E d)) Ω.isOpen.measurableSet _ hzero.2

def intrinsicTestPairLinear (Ω : TopologicalSpace.Opens (E d)) :
    TestFunction Ω ℝ ⊤ →ₗ[ℝ] RestrictedGraphL2 Ω :=
  (restrictGraphL2 Ω).toLinearMap.comp (testPairLinear Ω)

/-- Intrinsic H₀¹ is the closure of the actual restricted test/gradient pairs. -/
def intrinsicH01 (Ω : TopologicalSpace.Opens (E d)) :
    Submodule ℝ (RestrictedGraphL2 Ω) :=
  (LinearMap.range (intrinsicTestPairLinear Ω)).topologicalClosure

theorem intrinsicH01_isClosed (Ω : TopologicalSpace.Opens (E d)) :
    IsClosed (intrinsicH01 Ω : Set (RestrictedGraphL2 Ω)) :=
  Submodule.isClosed_topologicalClosure _

theorem intrinsicTestPairLinear_mem (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) : intrinsicTestPairLinear Ω φ ∈ intrinsicH01 Ω :=
  (LinearMap.range (intrinsicTestPairLinear Ω)).le_topologicalClosure ⟨φ, rfl⟩

theorem zeroExtendGraphL2_intrinsicTestPairLinear (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) :
    zeroExtendGraphL2 Ω (intrinsicTestPairLinear Ω φ) = testPairLinear Ω φ := by
  exact zeroExtendGraphL2_restrictGraphL2_H01 Ω
    ⟨testPairLinear Ω φ, testPairLinear_mem_H01 Ω φ⟩

/-- Every intrinsic H₀¹ class has its actual zero-extended weak-gradient
pair in ambient H₀¹. The assertion is proved from the test closure. -/
theorem zeroExtendGraphL2_mem_H01 (Ω : TopologicalSpace.Opens (E d))
    {q : RestrictedGraphL2 Ω} (hq : q ∈ intrinsicH01 Ω) :
    zeroExtendGraphL2 Ω q ∈ H01 Ω := by
  have hc : IsClosed {q : RestrictedGraphL2 Ω | zeroExtendGraphL2 Ω q ∈ H01 Ω} :=
    (H01_isClosed Ω).preimage (zeroExtendGraphL2 Ω).continuous
  apply (hc.closure_subset_iff.mpr ?_) hq
  rintro q ⟨φ, rfl⟩
  change zeroExtendGraphL2 Ω (intrinsicTestPairLinear Ω φ) ∈ H01 Ω
  rw [zeroExtendGraphL2_intrinsicTestPairLinear]
  exact testPairLinear_mem_H01 Ω φ

theorem restrictGraphL2_mem_intrinsicH01 (Ω : TopologicalSpace.Opens (E d))
    {q : GraphL2 d} (hq : q ∈ H01 Ω) : restrictGraphL2 Ω q ∈ intrinsicH01 Ω := by
  have hc : IsClosed {q : GraphL2 d | restrictGraphL2 Ω q ∈ intrinsicH01 Ω} :=
    (intrinsicH01_isClosed Ω).preimage (restrictGraphL2 Ω).continuous
  apply (hc.closure_subset_iff.mpr ?_) hq
  rintro q ⟨φ, rfl⟩
  exact intrinsicTestPairLinear_mem Ω φ

/-- The two genuine H¹ closures are isometrically equivalent in their
product L² norms. No boundary regularity is needed. -/
def intrinsicH01ZeroExtension (Ω : TopologicalSpace.Opens (E d)) :
    intrinsicH01 Ω ≃ₗᵢ[ℝ] H01 Ω where
  toFun q := ⟨zeroExtendGraphL2 Ω q, zeroExtendGraphL2_mem_H01 Ω q.property⟩
  invFun u := ⟨restrictGraphL2 Ω u, restrictGraphL2_mem_intrinsicH01 Ω u.property⟩
  left_inv q := by
    apply Subtype.ext
    exact restrictGraphL2_zeroExtendGraphL2 Ω q
  right_inv u := by
    apply Subtype.ext
    exact zeroExtendGraphL2_restrictGraphL2_H01 Ω u
  map_add' q r := by
    apply Subtype.ext
    exact map_add (zeroExtendGraphL2 Ω) (q : RestrictedGraphL2 Ω) (r : RestrictedGraphL2 Ω)
  map_smul' c q := by
    apply Subtype.ext
    exact map_smul (zeroExtendGraphL2 Ω) c (q : RestrictedGraphL2 Ω)
  norm_map' q := (zeroExtendGraphL2 Ω).norm_map q

theorem intrinsicH01ZeroExtension_value_ae (Ω : TopologicalSpace.Opens (E d))
    (u : intrinsicH01 Ω) :
    H01_value Ω (intrinsicH01ZeroExtension Ω u) =ᵐ[volume]
      (Ω : Set (E d)).indicator (u : RestrictedGraphL2 Ω).1 :=
  zeroExtendL2_coeFn (Ω : Set (E d)) Ω.isOpen.measurableSet _

theorem intrinsicH01ZeroExtension_gradient_ae (Ω : TopologicalSpace.Opens (E d))
    (u : intrinsicH01 Ω) :
    H01_gradient Ω (intrinsicH01ZeroExtension Ω u) =ᵐ[volume]
      (Ω : Set (E d)).indicator (u : RestrictedGraphL2 Ω).2 :=
  zeroExtendL2_coeFn (Ω : Set (E d)) Ω.isOpen.measurableSet _

theorem intrinsicH01ZeroExtension_eLpNorm (Ω : TopologicalSpace.Opens (E d))
    (u : intrinsicH01 Ω) (p : ℝ≥0∞) :
    eLpNorm (H01_value Ω (intrinsicH01ZeroExtension Ω u)) p volume =
      eLpNorm (u : RestrictedGraphL2 Ω).1 p (volume.restrict (Ω : Set (E d))) :=
  zeroExtendL2_eLpNorm (Ω : Set (E d)) Ω.isOpen.measurableSet _ p

theorem intrinsicH01ZeroExtension_energy (Ω : TopologicalSpace.Opens (E d))
    (u v : intrinsicH01 Ω) :
    (∫ x, inner ℝ (H01_gradient Ω (intrinsicH01ZeroExtension Ω u) x)
      (H01_gradient Ω (intrinsicH01ZeroExtension Ω v) x)) =
      ∫ x in (Ω : Set (E d)), inner ℝ ((u : RestrictedGraphL2 Ω).2 x)
        ((v : RestrictedGraphL2 Ω).2 x) :=
  zeroExtendL2_integral_inner (Ω : Set (E d)) Ω.isOpen.measurableSet _ _

/-- Actual extension from the intrinsic smaller domain into any larger
open domain: the two weak-gradient/function representatives are zero extended. -/
def intrinsicH01ExtendInto {D Ω : TopologicalSpace.Opens (E d)} (h : D ≤ Ω) :
    intrinsicH01 D →ₗᵢ[ℝ] H01 Ω :=
  (H01_inclusion h).comp (intrinsicH01ZeroExtension D).toLinearIsometry

theorem intrinsicH01ExtendInto_gradient_ae {D Ω : TopologicalSpace.Opens (E d)}
    (h : D ≤ Ω) (u : intrinsicH01 D) :
    H01_gradient Ω (intrinsicH01ExtendInto h u) =ᵐ[volume]
      (D : Set (E d)).indicator (u : RestrictedGraphL2 D).2 :=
  intrinsicH01ZeroExtension_gradient_ae D u

theorem intrinsicH01ExtendInto_eLpNorm {D Ω : TopologicalSpace.Opens (E d)}
    (h : D ≤ Ω) (u : intrinsicH01 D) (p : ℝ≥0∞) :
    eLpNorm (H01_value Ω (intrinsicH01ExtendInto h u)) p volume =
      eLpNorm (u : RestrictedGraphL2 D).1 p (volume.restrict (D : Set (E d))) :=
  intrinsicH01ZeroExtension_eLpNorm D u p

end RitzMain.Analysis.Sobolev
