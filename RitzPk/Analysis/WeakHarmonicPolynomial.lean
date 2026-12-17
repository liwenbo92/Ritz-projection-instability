import RitzPk.Polynomial.DerivativeDegree
import RitzPk.Polynomial.PhysicalGradient

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Distributions ENNReal

variable {d k : ℕ}

/-- Second directional derivatives in an actual orthonormal physical
basis.  The basis is explicit so a normal-facet chart can be used later. -/
def basisLaplacian (b : OrthonormalBasis (Fin d) ℝ (E d))
    (p : E d → ℝ) : E d → ℝ :=
  ∑ i, directional (b i) (directional (b i) p)

def polynomialLaplacian (p : E d → ℝ) : E d → ℝ :=
  basisLaplacian (EuclideanSpace.basisFun (Fin d) ℝ) p

theorem directional_sub (v : E d) {p q : E d → ℝ}
    (hp : Differentiable ℝ p) (hq : Differentiable ℝ q) :
    directional v (p - q) = directional v p - directional v q := by
  funext x
  change fderiv ℝ (p - q) x v = _
  rw [((hp x).hasFDerivAt.sub (hq x).hasFDerivAt).fderiv]
  rfl

theorem basisLaplacian_sub (b : OrthonormalBasis (Fin d) ℝ (E d))
    {l : ℕ} {p q : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) (hq : q ∈ totalDegreeSpace d l) :
    basisLaplacian b (p - q) = basisLaplacian b p - basisLaplacian b q := by
  have hdp : Differentiable ℝ p := (totalDegree_contDiff hp).differentiable (by simp)
  have hdq : Differentiable ℝ q := (totalDegree_contDiff hq).differentiable (by simp)
  unfold basisLaplacian
  simp_rw [directional_sub _ hdp hdq]
  have hsecond (i : Fin d) :
      directional (b i) (directional (b i) p - directional (b i) q) =
      directional (b i) (directional (b i) p) - directional (b i) (directional (b i) q) :=
    directional_sub _
      ((totalDegree_contDiff (directional_totalDegree_mem (b i) hp)).differentiable (by simp))
      ((totalDegree_contDiff (directional_totalDegree_mem (b i) hq)).differentiable (by simp))
  simp_rw [hsecond]
  rw [Finset.sum_sub_distrib]

theorem polynomialLaplacian_sub {l : ℕ} {p q : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) (hq : q ∈ totalDegreeSpace d l) :
    polynomialLaplacian (p - q) = polynomialLaplacian p - polynomialLaplacian q :=
  basisLaplacian_sub _ hp hq

theorem basisLaplacian_mem (b : OrthonormalBasis (Fin d) ℝ (E d))
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k) :
    basisLaplacian b p ∈ totalDegreeSpace d (k - 2) := by
  unfold basisLaplacian
  apply Submodule.sum_mem
  intro i hi
  simpa only [Nat.sub_sub] using
    directional_totalDegree_mem (b i) (directional_totalDegree_mem (b i) hp)

theorem polynomialLaplacian_mem {p : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) :
    polynomialLaplacian p ∈ totalDegreeSpace d (k - 2) :=
  basisLaplacian_mem _ hp

@[simp] theorem basisLaplacian_zero (b : OrthonormalBasis (Fin d) ℝ (E d)) :
    basisLaplacian b (0 : E d → ℝ) = 0 := by
  have hz (v : E d) : directional v (0 : E d → ℝ) = 0 := directional_const v 0
  simp [basisLaplacian, hz]

@[simp] theorem polynomialLaplacian_zero :
    polynomialLaplacian (0 : E d → ℝ) = 0 :=
  basisLaplacian_zero _

theorem inner_gradients_eq_sum (b : OrthonormalBasis (Fin d) ℝ (E d))
    (p q : E d → ℝ) (x : E d) :
    inner ℝ (gradient p x) (gradient q x) =
      ∑ i, directional (b i) p x * directional (b i) q x := by
  rw [← b.sum_inner_mul_inner (gradient p x) (gradient q x)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show inner ℝ (b i) (gradient q x) = inner ℝ (gradient q x) (b i) from real_inner_comm _ _]
  simp only [inner_gradient_left, directional]

private theorem test_directional_continuous
    (U : TopologicalSpace.Opens (E d)) (φ : TestFunction U ℝ ⊤) (v : E d) :
    Continuous (directional v (φ : E d → ℝ)) := by
  have hφ : ContDiff ℝ 1 (φ : E d → ℝ) := φ.contDiff.of_le (by simp)
  have hc : Continuous (fderiv ℝ (φ : E d → ℝ)) :=
    hφ.continuous_fderiv (by norm_num)
  exact hc.clm_apply continuous_const

private theorem test_directional_compact
    (U : TopologicalSpace.Opens (E d)) (φ : TestFunction U ℝ ⊤) (v : E d) :
    HasCompactSupport (directional v (φ : E d → ℝ)) :=
  (φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : E d →L[ℝ] ℝ => L v) rfl

/-- Green's identity against a genuine compact smooth test, in any
orthonormal basis.  There is no outer-boundary premise because the test
is compactly supported in the actual open set. -/
theorem polynomial_gradient_test_eq_neg_laplacian
    (b : OrthonormalBasis (Fin d) ℝ (E d))
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k)
    (U : TopologicalSpace.Opens (E d)) (φ : TestFunction U ℝ ⊤) :
    (∫ x : E d, inner ℝ (gradient p x) (gradient (φ : E d → ℝ) x)) =
      -(∫ x : E d, basisLaplacian b p x * φ x) := by
  classical
  let φtop : TestFunction (⊤ : TopologicalSpace.Opens (E d)) ℝ ⊤ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, by intro x hx; trivial⟩
  have hleft (i : Fin d) : Integrable (fun x : E d =>
      directional (b i) p x * directional (b i) (φ : E d → ℝ) x) volume := by
    have hc := ((totalDegree_contDiff (directional_totalDegree_mem (b i) hp)).continuous).mul
      (test_directional_continuous U φ (b i))
    exact hc.integrable_of_hasCompactSupport
      ((test_directional_compact U φ (b i)).mul_left)
  have hright (i : Fin d) : Integrable (fun x : E d =>
      directional (b i) (directional (b i) p) x * φ x) volume := by
    have hc := ((totalDegree_contDiff
      (directional_totalDegree_mem (b i) (directional_totalDegree_mem (b i) hp))).continuous).mul
      φ.contDiff.continuous
    exact hc.integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
  have hibp (i : Fin d) :
      (∫ x : E d, directional (b i) p x * directional (b i) (φ : E d → ℝ) x) =
      -(∫ x : E d, directional (b i) (directional (b i) p) x * φ x) := by
    simpa only [directional, inner_gradient_left, φtop] using!
      smooth_integral_gradient_test (directional (b i) p)
        ((totalDegree_contDiff (directional_totalDegree_mem (b i) hp)).of_le (by simp))
        φtop (b i)
  simp_rw [inner_gradients_eq_sum b]
  rw [integral_finset_sum _ (fun i _ => hleft i)]
  simp_rw [hibp]
  rw [Finset.sum_neg_distrib]
  congr 1
  unfold basisLaplacian
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact (integral_finset_sum _ (fun i _ => hright i)).symm

/-- The actual weak harmonicity predicate uses *all* real smooth compact
tests on U.  It is meaningful for a local representative without a global
H01 condition. -/
def WeaklyHarmonicOn (U : TopologicalSpace.Opens (E d)) (p : E d → ℝ) : Prop :=
  ∀ φ : TestFunction U ℝ ⊤,
    (∫ x : E d, inner ℝ (gradient p x) (gradient (φ : E d → ℝ) x)) = 0

/-- Fundamental lemma on an actual open set.  The Laplacian is first
identified almost everywhere there; continuity and polynomial identity
then give the global polynomial statement. -/
theorem basisLaplacian_eq_zero_of_weaklyHarmonic
    (b : OrthonormalBasis (Fin d) ℝ (E d))
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k)
    (U : TopologicalSpace.Opens (E d)) (hne : (U : Set (E d)).Nonempty)
    (hweak : WeaklyHarmonicOn U p) : basisLaplacian b p = 0 := by
  have hmem := basisLaplacian_mem b hp
  have hcont := (totalDegree_contDiff hmem).continuous
  have hlocal := hcont.locallyIntegrable (μ := volume)
  have hae : ∀ᵐ x ∂(volume : Measure (E d)),
      x ∈ (U : Set (E d)) → basisLaplacian b p x = 0 := by
    apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hlocal.locallyIntegrableOn (U : Set (E d)))
    intro f hf hcompact hsupport
    let φ : TestFunction U ℝ ⊤ := ⟨f, hf, hcompact, hsupport⟩
    have hi := polynomial_gradient_test_eq_neg_laplacian b hp U φ
    have hz := hweak φ
    have hz' : (∫ x : E d, basisLaplacian b p x * f x) = 0 := by
      change (∫ x : E d, inner ℝ (gradient p x) (gradient f x)) = 0 at hz
      change (∫ x : E d, inner ℝ (gradient p x) (gradient f x)) =
        -(∫ x : E d, basisLaplacian b p x * f x) at hi
      linarith
    simpa only [smul_eq_mul, mul_comm] using hz'
  have hae' : basisLaplacian b p =ᵐ[volume.restrict (U : Set (E d))] 0 :=
    (ae_restrict_iff' U.isOpen.measurableSet).mpr hae
  exact totalDegree_eq_of_ae_eq_on_open hmem (const_mem d 0 0)
    U.isOpen hne hae'

theorem polynomialLaplacian_eq_zero_of_weaklyHarmonic
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k)
    (U : TopologicalSpace.Opens (E d)) (hne : (U : Set (E d)).Nonempty)
    (hweak : WeaklyHarmonicOn U p) : polynomialLaplacian p = 0 :=
  basisLaplacian_eq_zero_of_weaklyHarmonic _ hp U hne hweak

theorem weaklyHarmonic_of_basisLaplacian_eq_zero
    (b : OrthonormalBasis (Fin d) ℝ (E d))
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k)
    (U : TopologicalSpace.Opens (E d)) (hz : basisLaplacian b p = 0) :
    WeaklyHarmonicOn U p := by
  intro φ
  rw [polynomial_gradient_test_eq_neg_laplacian b hp U φ, hz]
  simp

theorem weaklyHarmonic_iff_polynomialLaplacian_eq_zero
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k)
    (U : TopologicalSpace.Opens (E d)) (hne : (U : Set (E d)).Nonempty) :
    WeaklyHarmonicOn U p ↔ polynomialLaplacian p = 0 :=
  ⟨polynomialLaplacian_eq_zero_of_weaklyHarmonic hp U hne,
    weaklyHarmonic_of_basisLaplacian_eq_zero _ hp U⟩

/-- Vanishing of the physical Laplacian is independent of the chosen
orthonormal basis.  Both bases have already been identified with the
same integral testing identity. -/
theorem basisLaplacian_eq_zero_of_polynomialLaplacian_eq_zero
    (b : OrthonormalBasis (Fin d) ℝ (E d))
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k)
    (hz : polynomialLaplacian p = 0) : basisLaplacian b p = 0 := by
  apply basisLaplacian_eq_zero_of_weaklyHarmonic b hp ⊤ ⟨0, by trivial⟩
  exact weaklyHarmonic_of_basisLaplacian_eq_zero _ hp ⊤ hz

/-- Localize testing of a possibly piecewise vector field to an actual
open polynomial cell interior.  Values on a removed boundary are never
used, and the AE identification is only required on this actual open set. -/
theorem weaklyHarmonic_of_local_gradient_tests
    (G U : TopologicalSpace.Opens (E d)) (hUG : U ≤ G)
    (V : E d → E d) (p : E d → ℝ)
    (hgrad : V =ᵐ[volume.restrict (U : Set (E d))] gradient p)
    (htest : ∀ φ : TestFunction G ℝ ⊤,
      (∫ x : E d, inner ℝ (V x) (gradient (φ : E d → ℝ) x)) = 0) :
    WeaklyHarmonicOn U p := by
  intro φ
  let φG : TestFunction G ℝ ⊤ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUG⟩
  have he : (∫ x : E d, inner ℝ (V x) (gradient (φG : E d → ℝ) x)) =
      ∫ x : E d, inner ℝ (gradient p x) (gradient (φ : E d → ℝ) x) := by
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' U.isOpen.measurableSet).mp hgrad] with x hx
    by_cases hxU : x ∈ (U : Set (E d))
    · rw [hx hxU]
      rfl
    · have hnot : x ∉ tsupport (φ : E d → ℝ) := fun h => hxU (φ.tsupport_subset h)
      change inner ℝ (V x) (gradient (φ : E d → ℝ) x) = _
      simp only [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero, inner_zero_right]
  exact he.symm.trans (htest φG)

/-- Every full-dimensional polynomial cell of a field annihilating all
smooth tests is harmonic.  The statement deliberately stops before the
separate interior-facet flux step. -/
theorem polynomial_cell_harmonic_of_all_smooth_tests
    (G U : TopologicalSpace.Opens (E d)) (hUG : U ≤ G)
    (hne : (U : Set (E d)).Nonempty) (V : E d → E d)
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k)
    (hgrad : V =ᵐ[volume.restrict (U : Set (E d))] gradient p)
    (htest : ∀ φ : TestFunction G ℝ ⊤,
      (∫ x : E d, inner ℝ (V x) (gradient (φ : E d → ℝ) x)) = 0) :
    polynomialLaplacian p = 0 :=
  polynomialLaplacian_eq_zero_of_weaklyHarmonic hp U hne
    (weaklyHarmonic_of_local_gradient_tests G U hUG V p hgrad htest)

/-- A proved nonzero polynomial Laplacian supplies an actual signed
compact smooth detector in any prescribed nonempty open patch.  This is
a conclusion, not a detector-existence field in an input record. -/
theorem exists_smooth_polynomial_detector
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k)
    (U : TopologicalSpace.Opens (E d)) (hne : (U : Set (E d)).Nonempty)
    (hnot : polynomialLaplacian p ≠ 0) :
    ∃ φ : TestFunction U ℝ ⊤,
      (∫ x : E d, inner ℝ (gradient p x) (gradient (φ : E d → ℝ) x)) ≠ 0 := by
  by_contra hn
  push_neg at hn
  exact hnot (polynomialLaplacian_eq_zero_of_weaklyHarmonic hp U hne hn)

def polynomialTestEnergyLinear (U : TopologicalSpace.Opens (E d))
    {p : E d → ℝ} (hp : p ∈ totalDegreeSpace d k) :
    TestFunction U ℝ ⊤ →ₗ[ℝ] ℝ where
  toFun φ := ∫ x : E d, inner ℝ (gradient p x) (gradient (φ : E d → ℝ) x)
  map_add' φ ψ := by
    have hint (χ : TestFunction U ℝ ⊤) : Integrable
        (fun x : E d => polynomialLaplacian p x * χ x) volume :=
      (((totalDegree_contDiff (polynomialLaplacian_mem hp)).continuous).mul
        χ.contDiff.continuous).integrable_of_hasCompactSupport χ.hasCompactSupport.mul_left
    rw [polynomial_gradient_test_eq_neg_laplacian (EuclideanSpace.basisFun (Fin d) ℝ) hp U,
      polynomial_gradient_test_eq_neg_laplacian (EuclideanSpace.basisFun (Fin d) ℝ) hp U,
      polynomial_gradient_test_eq_neg_laplacian (EuclideanSpace.basisFun (Fin d) ℝ) hp U]
    change -(∫ x : E d, polynomialLaplacian p x * (φ x + ψ x)) = _
    simp_rw [mul_add]
    rw [integral_add (hint φ) (hint ψ), neg_add]
    rfl
  map_smul' r φ := by
    rw [polynomial_gradient_test_eq_neg_laplacian (EuclideanSpace.basisFun (Fin d) ℝ) hp U,
      polynomial_gradient_test_eq_neg_laplacian (EuclideanSpace.basisFun (Fin d) ℝ) hp U]
    change -(∫ x : E d, polynomialLaplacian p x * (r * φ x)) =
      r * -(∫ x : E d, polynomialLaplacian p x * φ x)
    simp_rw [show ∀ x, polynomialLaplacian p x * (r * φ x) =
      r * (polynomialLaplacian p x * φ x) by intro x; ring]
    rw [integral_const_mul]
    ring

@[simp] theorem polynomialTestEnergyLinear_apply
    (U : TopologicalSpace.Opens (E d)) {p : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) (φ : TestFunction U ℝ ⊤) :
    polynomialTestEnergyLinear U hp φ =
      ∫ x : E d, inner ℝ (gradient p x) (gradient (φ : E d → ℝ) x) := rfl

end RitzPk
