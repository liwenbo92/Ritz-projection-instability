import RitzPk.Completion.Core.HurwitzExponential
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Exact complexification of a finite real coefficient operator

The real and imaginary parts are both retained.  Complexification is a
continuous ring homomorphism on the endomorphism algebras, so Mathlib's
`map_exp` identifies the actual real and complex operator exponentials.
The ordinary finite-product norm on real coefficients is preserved by
their coordinatewise inclusion in complex coefficients.  No adapted
norm, quotient, or additional stability hypothesis is introduced.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.FiniteRealStability

variable {ι : Type*} [Fintype ι]

abbrev RealEnd (ι : Type*) [Fintype ι] := (ι → ℝ) →L[ℝ] (ι → ℝ)
abbrev ComplexEnd (ι : Type*) [Fintype ι] := (ι → ℂ) →L[ℂ] (ι → ℂ)

def realPart (z : ι → ℂ) : ι → ℝ := fun i => (z i).re
def imagPart (z : ι → ℂ) : ι → ℝ := fun i => (z i).im
def ofReal (x : ι → ℝ) : ι → ℂ := fun i => (x i : ℂ)

@[simp] theorem realPart_add (z w : ι → ℂ) :
    realPart (z+w)=realPart z+realPart w := rfl

@[simp] theorem imagPart_add (z w : ι → ℂ) :
    imagPart (z+w)=imagPart z+imagPart w := rfl

theorem realPart_smul (c : ℂ) (z : ι → ℂ) :
    realPart (c • z)=c.re • realPart z-c.im • imagPart z := by
  funext i
  simp only [realPart,imagPart,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,Complex.mul_re]

theorem imagPart_smul (c : ℂ) (z : ι → ℂ) :
    imagPart (c • z)=c.re • imagPart z+c.im • realPart z := by
  funext i
  simp only [realPart,imagPart,Pi.smul_apply,Pi.add_apply,smul_eq_mul,Complex.mul_im]

@[simp] theorem realPart_ofReal (x : ι → ℝ) : realPart (ofReal x)=x := rfl
@[simp] theorem imagPart_ofReal (x : ι → ℝ) : imagPart (ofReal x)=0 := rfl

def complexifyLinear (A : RealEnd ι) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun z i := ⟨A (realPart z) i,A (imagPart z) i⟩
  map_add' z w := by
    funext i
    apply Complex.ext <;> simp only [realPart_add,imagPart_add,map_add,
      Pi.add_apply,Complex.add_re,Complex.add_im]
  map_smul' c z := by
    funext i
    apply Complex.ext <;>
      simp only [realPart_smul,imagPart_smul,map_sub,map_add,map_smul,
        Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        Complex.mul_re,Complex.mul_im,RingHom.id_apply]

def complexify (A : RealEnd ι) : ComplexEnd ι :=
  LinearMap.toContinuousLinearMap (complexifyLinear A)

@[simp] theorem complexify_apply_re (A : RealEnd ι) (z : ι → ℂ) (i : ι) :
    (complexify A z i).re=A (realPart z) i := rfl

@[simp] theorem complexify_apply_im (A : RealEnd ι) (z : ι → ℂ) (i : ι) :
    (complexify A z i).im=A (imagPart z) i := rfl

@[simp] theorem realPart_complexify (A : RealEnd ι) (z : ι → ℂ) :
    realPart (complexify A z)=A (realPart z) := rfl

@[simp] theorem imagPart_complexify (A : RealEnd ι) (z : ι → ℂ) :
    imagPart (complexify A z)=A (imagPart z) := rfl

@[simp] theorem complexify_ofReal (A : RealEnd ι) (x : ι → ℝ) :
    complexify A (ofReal x)=ofReal (A x) := by
  funext i
  apply Complex.ext
  · change A (realPart (ofReal x)) i=A x i
    rw [realPart_ofReal]
  · change A (imagPart (ofReal x)) i=0
    simp only [imagPart_ofReal,map_zero,Pi.zero_apply]

@[simp] theorem complexify_zero : complexify (0 : RealEnd ι)=0 := by
  apply ContinuousLinearMap.ext
  intro z
  funext i
  apply Complex.ext <;> simp

@[simp] theorem complexify_one : complexify (1 : RealEnd ι)=1 := by
  apply ContinuousLinearMap.ext
  intro z
  funext i
  apply Complex.ext <;> rfl

@[simp] theorem complexify_add (A B : RealEnd ι) :
    complexify (A+B)=complexify A+complexify B := by
  apply ContinuousLinearMap.ext
  intro z
  funext i
  apply Complex.ext <;> simp

@[simp] theorem complexify_mul (A B : RealEnd ι) :
    complexify (A*B)=complexify A*complexify B := by
  apply ContinuousLinearMap.ext
  intro z
  funext i
  apply Complex.ext <;>
    simp only [mul_apply_eq_comp,complexify_apply_re,complexify_apply_im,
      realPart_complexify,imagPart_complexify]

theorem complexify_smul_real (r : ℝ) (A : RealEnd ι) :
    complexify (r • A)=(r : ℂ) • complexify A := by
  apply ContinuousLinearMap.ext
  intro z
  funext i
  apply Complex.ext <;>
    simp [smul_eq_mul,Complex.mul_re,Complex.mul_im]

/-- Linearity in the original real operator supplies continuity on the
finite-dimensional endomorphism space. -/
def complexifyOperatorLinear : RealEnd ι →ₗ[ℝ] ComplexEnd ι where
  toFun := complexify
  map_add' := complexify_add
  map_smul' r A := by
    apply ContinuousLinearMap.ext
    intro z
    funext i
    apply Complex.ext <;> simp [Complex.real_smul,smul_eq_mul,Complex.mul_re,Complex.mul_im]

def complexifyRingHom : RealEnd ι →+* ComplexEnd ι where
  toFun := complexify
  map_zero' := complexify_zero
  map_one' := complexify_one
  map_add' := complexify_add
  map_mul' := complexify_mul

theorem complexify_continuous : Continuous (complexify (ι := ι)) :=
  (LinearMap.toContinuousLinearMap (complexifyOperatorLinear (ι := ι))).continuous

/-- Mapping the actual exponential through the continuous ring map,
without an ODE uniqueness assumption or a replacement flow. -/
theorem complexify_exp (A : RealEnd ι) :
    complexify (NormedSpace.exp A)=NormedSpace.exp (complexify A) := by
  letI : NormedAlgebra ℚ (RealEnd ι) := .restrictScalars ℚ ℝ _
  letI : NormedAlgebra ℚ (ComplexEnd ι) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (complexifyRingHom (ι := ι)) complexify_continuous A

theorem ofReal_exp_apply (A : RealEnd ι) (t : ℝ) (x : ι → ℝ) :
    ofReal (NormedSpace.exp (t • A) x)=
      NormedSpace.exp ((t : ℂ) • complexify A) (ofReal x) := by
  rw [← complexify_smul_real,← complexify_exp,complexify_ofReal]

/-- The fixed standard coefficient norm is preserved by the real
coordinate inclusion; no assertion is made about arbitrary adapted norms. -/
@[simp] theorem norm_ofReal (x : ι → ℝ) : ‖ofReal x‖=‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro i
    simpa only [ofReal,Complex.norm_real] using norm_le_pi_norm x i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (ofReal x))).mpr
    intro i
    simpa only [ofReal,Complex.norm_real] using norm_le_pi_norm (ofReal x) i

theorem norm_exp_real_le_complex (A : RealEnd ι) (t : ℝ) :
    ‖NormedSpace.exp (t • A)‖ ≤ ‖NormedSpace.exp ((t : ℂ) • complexify A)‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  calc
    ‖NormedSpace.exp (t • A) x‖ = ‖ofReal (NormedSpace.exp (t • A) x)‖ :=
      (norm_ofReal _).symm
    _ = ‖NormedSpace.exp ((t : ℂ) • complexify A) (ofReal x)‖ := by
      rw [ofReal_exp_apply]
    _ ≤ ‖NormedSpace.exp ((t : ℂ) • complexify A)‖*‖ofReal x‖ :=
      (NormedSpace.exp ((t : ℂ) • complexify A)).le_opNorm _
    _ = ‖NormedSpace.exp ((t : ℂ) • complexify A)‖*‖x‖ := by rw [norm_ofReal]

/-- The continuous and algebraic spectra coincide in this actual
finite-dimensional space.  The latter has genuine eigenvectors. -/
theorem exists_eigenvector_of_mem_spectrum (A : ComplexEnd ι) (z : ℂ)
    (hz : z ∈ spectrum ℂ A) :
    ∃ w : ι → ℂ, w ≠ 0 ∧ A w=z • w := by
  rw [ContinuousLinearMap.spectrum_eq] at hz
  obtain ⟨w,hw⟩ := (Module.End.HasEigenvalue.of_mem_spectrum hz).exists_hasEigenvector
  exact ⟨w,(Module.End.hasEigenvector_iff.mp hw).2,hw.apply_eq_smul⟩

/-- Arbitrary real/imaginary mode exclusion controls every complex
spectral value, including all nonreal eigenvalues. -/
theorem spectrum_re_neg_of_mode_exclusion (A : RealEnd ι)
    (hmode : ∀ (a b : ℝ), 0 ≤ a → ∀ u v : ι → ℝ,
      A u=a • u-b • v → A v=b • u+a • v → u=0 ∧ v=0) :
    ∀ z ∈ spectrum ℂ (complexify A), z.re < 0 := by
  intro z hz
  by_contra hnot
  obtain ⟨w,hw,heig⟩ := exists_eigenvector_of_mem_spectrum (complexify A) z hz
  have hre : A (realPart w)=z.re • realPart w-z.im • imagPart w := by
    have h := congrArg realPart heig
    simpa only [realPart_complexify,realPart_smul] using h
  have him : A (imagPart w)=z.im • realPart w+z.re • imagPart w := by
    have h := congrArg imagPart heig
    simpa only [imagPart_complexify,imagPart_smul,add_comm] using h
  obtain ⟨hr,hi⟩ := hmode z.re z.im (le_of_not_gt hnot)
    (realPart w) (imagPart w) hre him
  apply hw
  funext i
  apply Complex.ext
  · exact congrFun hr i
  · exact congrFun hi i

/-- The full real coefficient operator has a uniform-in-time norm
envelope once all its nonnegative-growth real/imaginary modes vanish. -/
theorem exists_exponential_envelope [Nonempty ι] (A : RealEnd ι)
    (hmode : ∀ (a b : ℝ), 0 ≤ a → ∀ u v : ι → ℝ,
      A u=a • u-b • v → A v=b • u+a • v → u=0 ∧ v=0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • A)‖ ≤ C*Real.exp (-c*t) := by
  obtain ⟨C,c,hC,hc,hbound⟩ := Hurwitz.exists_exponential_envelope (complexify A)
    (spectrum_re_neg_of_mode_exclusion A hmode)
  exact ⟨C,c,hC,hc,fun t ht => (norm_exp_real_le_complex A t).trans (hbound t ht)⟩

end RitzPk.Completion.FiniteRealStability
