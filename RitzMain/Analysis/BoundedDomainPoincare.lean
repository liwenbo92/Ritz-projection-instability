import RitzMain.Analysis.LipschitzWeakGradient
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic

/-!
Poincare's L2 inequality for actual smooth compactly supported tests on an
arbitrary bounded open subset of real Euclidean space, in every d >= 2.

Above dimension two the installed bounded-support Sobolev inequality is
used at p=2. In dimension two its endpoint L2/L1-derivative inequality is
combined with Holder on the fixed finite-measure domain. The positive
finite constant is chosen before every test. Norms and gradients are the
literal Euclidean/Lebesgue ones; no Sobolev coercivity or trace oracle is
assumed. Extension to the H1 closure remains a separate theorem.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Poincare
open MeasureTheory Set
open scoped Distributions NNReal ENNReal

variable {d : ℕ}

theorem test_fderiv_support_subset
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (φ : TestFunction Ω ℝ ⊤) :
    Function.support (fderiv ℝ φ) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
  (support_fderiv_subset ℝ).trans φ.tsupport_subset

theorem test_gradient_support_subset
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (φ : TestFunction Ω ℝ ⊤) :
    Function.support (gradient φ) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  intro x hx
  by_contra hxΩ
  have hxnot : x ∉ tsupport φ := fun hs => hxΩ (φ.tsupport_subset hs)
  have hz : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hxnot
  have hgrad : gradient φ x = 0 := by simp only [gradient, hz, map_zero]
  exact hx hgrad

theorem test_memLp_function_gradient
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) (φ : TestFunction Ω ℝ ⊤)
    (p : ℝ≥0∞) : MemLp φ p volume ∧ MemLp (gradient φ) p volume := by
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  exact ⟨hC.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport,
    WeakGradient.compact_lipschitz_memLp_gradient hC φ.hasCompactSupport p⟩

/-- The physical Euclidean gradient norm equals the norm of the actual
Frechet derivative, for every exponent and measure. -/
theorem eLpNorm_gradient_eq_fderiv (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ≥0∞) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    eLpNorm (gradient f) p μ = eLpNorm (fderiv ℝ f) p μ := by
  apply eLpNorm_congr_norm_ae
  exact Filter.Eventually.of_forall (fun x => by
    simp only [gradient, LinearIsometryEquiv.norm_map])

/-- Holder on a fixed bounded support set, without any positivity of its
measure assumption. The finite factor is independent of the function. -/
theorem eLpNorm_one_le_measure_factor_mul_eLpNorm_two
    {F : Type*} [NormedAddCommGroup F]
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : Bornology.IsBounded s)
    {f : EuclideanSpace ℝ (Fin d) → F}
    (hf : AEStronglyMeasurable f volume) (hsupport : Function.support f ⊆ s) :
    eLpNorm f 1 volume ≤
      (((volume s).toNNReal ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) * eLpNorm f 2 volume := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (μ := volume.restrict s) (p := 1) (q := 2) (by norm_num) hf.restrict
  rw [eLpNorm_restrict_eq_of_support_subset hsupport,
    eLpNorm_restrict_eq_of_support_subset hsupport] at h
  have hfactor : (volume s) ^ (1 / 2 : ℝ) =
      ((((volume s).toNNReal) ^ (1 / 2 : ℝ) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_rpow_of_nonneg _ (by norm_num),
      ENNReal.coe_toNNReal hs.measure_lt_top.ne]
  have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
    norm_num
  rw [Measure.restrict_apply_univ, hexp, hfactor] at h
  simpa only [mul_comm] using h

/-- A finite nonnegative Sobolev constant on the fixed bounded domain.
The proof includes the endpoint d=2 case rather than requiring d>2. -/
theorem exists_test_eLpNorm_fderiv_constant (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ≥0, ∀ φ : TestFunction Ω ℝ ⊤,
      eLpNorm φ 2 volume ≤ (C : ℝ≥0∞) * eLpNorm (fderiv ℝ φ) 2 volume := by
  by_cases hdim : d = 2
  · subst d
    let S : ℝ≥0 := eLpNormLESNormFDerivOneConst
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) 2
    let M : ℝ≥0 := (volume (Ω : Set (EuclideanSpace ℝ (Fin 2)))).toNNReal ^ (1 / 2 : ℝ)
    refine ⟨S * M, ?_⟩
    intro φ
    have hp : NNReal.HolderConjugate
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) (2 : ℝ≥0) := by
      simpa only [finrank_euclideanSpace_fin, Nat.cast_ofNat] using
        NNReal.HolderConjugate.two_two
    have hS := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 φ) φ.hasCompactSupport hp
    have hM := eLpNorm_one_le_measure_factor_mul_eLpNorm_two
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) hΩ
      (measurable_fderiv ℝ φ).aestronglyMeasurable (test_fderiv_support_subset Ω φ)
    calc
      eLpNorm φ 2 volume ≤ (S : ℝ≥0∞) * eLpNorm (fderiv ℝ φ) 1 volume := hS
      _ ≤ (S : ℝ≥0∞) * ((M : ℝ≥0∞) * eLpNorm (fderiv ℝ φ) 2 volume) :=
        mul_le_mul_right hM _
      _ = ((S * M : ℝ≥0) : ℝ≥0∞) * eLpNorm (fderiv ℝ φ) 2 volume := by
        simp only [ENNReal.coe_mul, mul_assoc]
  · have hbig : 2 < d := by omega
    refine ⟨eLpNormLESNormFDerivOfLeConst ℝ
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (Ω : Set _) 2 2, ?_⟩
    intro φ
    apply eLpNorm_le_eLpNorm_fderiv volume
      (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 φ)
      ((subset_tsupport φ).trans φ.tsupport_subset) (by norm_num) ?_ hΩ
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast hbig

/-- One positive finite constant precedes every test, and the same
constant controls both the global and domain-restricted physical norms. -/
theorem exists_test_eLpNorm_gradient_poincare (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ φ : TestFunction Ω ℝ ⊤,
      (eLpNorm φ 2 volume ≤ (C : ℝ≥0∞) * eLpNorm (gradient φ) 2 volume) ∧
      (eLpNorm φ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        (C : ℝ≥0∞) * eLpNorm (gradient φ) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
  obtain ⟨C, hC⟩ := exists_test_eLpNorm_fderiv_constant hd Ω hΩ
  refine ⟨C + 1, by positivity, ?_⟩
  intro φ
  have hcoef : (C : ℝ≥0∞) ≤ ((C + 1 : ℝ≥0) : ℝ≥0∞) := by
    exact_mod_cast (le_add_of_nonneg_right (by positivity : (0 : ℝ≥0) ≤ 1) : C ≤ C + 1)
  have hglobal : eLpNorm φ 2 volume ≤
      (((C + 1 : ℝ≥0)) : ℝ≥0∞) * eLpNorm (gradient φ) 2 volume := by
    rw [eLpNorm_gradient_eq_fderiv]
    exact (hC φ).trans (mul_le_mul_left hcoef _)
  refine ⟨hglobal, ?_⟩
  rwa [eLpNorm_restrict_eq_of_support_subset ((subset_tsupport φ).trans φ.tsupport_subset),
    eLpNorm_restrict_eq_of_support_subset (test_gradient_support_subset Ω φ)]

/-- Real L2 norms of genuine functions, with MemLp established for both
the test and its actual gradient before taking ENNReal.toReal. -/
theorem exists_test_lpNorm_gradient_poincare (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ φ : TestFunction Ω ℝ ⊤,
      lpNorm φ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ≤
        C * lpNorm (gradient φ) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨C, hC, hbound⟩ := exists_test_eLpNorm_gradient_poincare hd Ω hΩ
  refine ⟨C, by exact_mod_cast hC, ?_⟩
  intro φ
  have hmem := test_memLp_function_gradient Ω φ 2
  have hφ := hmem.1.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hgrad := hmem.2.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hgrad.eLpNorm_ne_top) (hbound φ).2
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal,
    toReal_eLpNorm hφ.aestronglyMeasurable, toReal_eLpNorm hgrad.aestronglyMeasurable] using hreal

/-- The identical estimate in the actual L2 spaces, valid for any proofs
of the already established test/gradient MemLp membership. -/
theorem exists_test_Lp_norm_gradient_poincare (hd : 2 ≤ d)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : TestFunction Ω ℝ ⊤)
      (hf : MemLp φ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (hg : MemLp (gradient φ) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      ‖hf.toLp φ‖ ≤ C * ‖hg.toLp (gradient φ)‖ := by
  obtain ⟨C, hC, hbound⟩ := exists_test_lpNorm_gradient_poincare hd Ω hΩ
  refine ⟨C, hC, ?_⟩
  intro φ hf hg
  simpa only [Lp.norm_toLp, toReal_eLpNorm hf.aestronglyMeasurable,
    toReal_eLpNorm hg.aestronglyMeasurable] using hbound φ

end RitzMain.Analysis.Poincare
