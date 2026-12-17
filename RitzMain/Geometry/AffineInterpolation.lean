import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic

/-!
Actual vector-valued affine nodal P1 interpolation in arbitrary dimension.
The vertices form a genuine affine basis of the physical real normed space.
The finite basis, barycentric coordinates and affine maps are the installed
mathematical objects, rather than an abstract interpolation oracle.
-/

set_option autoImplicit false
open Set
open scoped BigOperators NNReal

namespace RitzMain.Geometry.AffineInterpolation
noncomputable section

variable {ι : Type*} [Fintype ι]
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def nodal (b : AffineBasis ι ℝ E) (u : ι → F) : E →ᵃ[ℝ] F := by
  classical
  exact {
    toFun := fun x => ∑ i, b.coord i x • u i
    linear := ∑ i, ((b.coord i).linear).smulRight (u i)
    map_vadd' := by
      intro x v
      have hcoord (i : ι) : b.coord i (v + x) = (b.coord i).linear v + b.coord i x :=
        (b.coord i).map_vadd x v
      simp only [vadd_eq_add, hcoord, add_smul, Finset.sum_add_distrib,
        LinearMap.sum_apply, LinearMap.smulRight_apply] }

@[simp] theorem nodal_apply (b : AffineBasis ι ℝ E) (u : ι → F) (x : E) :
    nodal b u x = ∑ i, b.coord i x • u i := rfl

@[simp] theorem nodal_vertex (b : AffineBasis ι ℝ E) (u : ι → F) (j : ι) :
    nodal b u (b j) = u j := by
  classical
  simp [nodal_apply, AffineBasis.coord_apply]

theorem nodal_unique (b : AffineBasis ι ℝ E) (u : ι → F) (f : E →ᵃ[ℝ] F)
    (hf : ∀ i, f (b i) = u i) : f = nodal b u := by
  apply AffineMap.ext_on b.tot
  rintro x ⟨i, rfl⟩
  exact (hf i).trans (nodal_vertex b u i).symm

theorem nodal_affine_exact (b : AffineBasis ι ℝ E) (f : E →ᵃ[ℝ] F) :
    nodal b (f ∘ b) = f := by
  exact (nodal_unique b (f ∘ b) f (fun _ => rfl)).symm

theorem coord_nonneg (b : AffineBasis ι ℝ E) {x : E}
    (hx : x ∈ convexHull ℝ (range b)) (i : ι) : 0 ≤ b.coord i x := by
  rw [b.convexHull_eq_nonneg_coord] at hx
  exact hx i

/-- Interpolation does not increase a common nodal norm bound inside the
actual physical simplex. -/
theorem nodal_norm_le (b : AffineBasis ι ℝ E) (u : ι → F) {x : E}
    (hx : x ∈ convexHull ℝ (range b)) {M : ℝ} (hM : ∀ i, ‖u i‖ ≤ M) :
    ‖nodal b u x‖ ≤ M := by
  classical
  calc
    ‖nodal b u x‖ ≤ ∑ i, ‖b.coord i x • u i‖ := norm_sum_le _ _
    _ = ∑ i, b.coord i x * ‖u i‖ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (coord_nonneg b hx i)]
    _ ≤ ∑ i, b.coord i x * M := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hM i) (coord_nonneg b hx i))
    _ = M := by rw [← Finset.sum_mul, b.sum_coord_apply_eq_one, one_mul]

/-- Common physical nodal values give equality on the convex hull of all shared
vertices. A mesh must separately prove that this is its actual shared face. -/
theorem nodal_eq_on_shared_vertices_hull {κ : Type*} [Fintype κ]
    (b : AffineBasis ι ℝ E) (c : AffineBasis κ ℝ E) (u : E → F) :
    EqOn (nodal b (u ∘ b)) (nodal c (u ∘ c))
      (convexHull ℝ (range b ∩ range c)) := by
  apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
  rintro x ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  rw [← hi, nodal_vertex, Function.comp_apply, hi, ← hj, nodal_vertex]
  rfl

/-- The actual first-order affine polynomial, with a supplied continuous linear
coefficient. Later estimates instantiate this coefficient with the true fderiv. -/
def firstOrderAffine (x : E) (c : F) (L : E →L[ℝ] F) : E →ᵃ[ℝ] F where
  toFun y := c + L (y - x)
  linear := L.toLinearMap
  map_vadd' y v := by
    change c + L (v + y - x) = L v + (c + L (y - x))
    rw [add_sub_assoc, map_add]
    abel

@[simp] theorem firstOrderAffine_apply (x y : E) (c : F) (L : E →L[ℝ] F) :
    firstOrderAffine x c L y = c + L (y - x) := rfl

theorem nodal_sub_firstOrder (b : AffineBasis ι ℝ E) (f : E → F) (x : E)
    (L : E →L[ℝ] F) :
    nodal b (f ∘ b) - firstOrderAffine x (f x) L =
      nodal b (fun i => f (b i) - f x - L (b i - x)) := by
  apply nodal_unique
  intro i
  simp only [AffineMap.coe_sub, Pi.sub_apply, nodal_vertex, Function.comp_apply,
    firstOrderAffine_apply]
  abel

theorem nodal_error_eq_remainder (b : AffineBasis ι ℝ E) (f : E → F) (x : E)
    (L : E →L[ℝ] F) :
    nodal b (f ∘ b) x - f x =
      nodal b (fun i => f (b i) - f x - L (b i - x)) x := by
  have he := congrArg (fun A : E →ᵃ[ℝ] F => A x) (nodal_sub_firstOrder b f x L)
  simpa only [AffineMap.coe_sub, Pi.sub_apply, firstOrderAffine_apply, sub_self,
    map_zero, add_zero] using he

variable [FiniteDimensional ℝ E]

theorem nodal_continuous (b : AffineBasis ι ℝ E) (u : ι → F) :
    Continuous (nodal b u) := (nodal b u).continuous_of_finiteDimensional

def nodalContinuous (b : AffineBasis ι ℝ E) (u : ι → F) : E →ᴬ[ℝ] F :=
  ⟨nodal b u, nodal_continuous b u⟩

theorem nodal_smooth (b : AffineBasis ι ℝ E) (u : ι → F) :
    ContDiff ℝ ⊤ (nodal b u) := (nodalContinuous b u).contDiff

def coordDerivative (b : AffineBasis ι ℝ E) (i : ι) : E →L[ℝ] ℝ :=
  (⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩ : E →ᴬ[ℝ] ℝ).contLinear

def nodalDerivative (b : AffineBasis ι ℝ E) (u : ι → F) : E →L[ℝ] F :=
  (nodalContinuous b u).contLinear

@[simp] theorem coordDerivative_apply (b : AffineBasis ι ℝ E) (i : ι) (v : E) :
    coordDerivative b i v = (b.coord i).linear v := rfl

theorem nodalDerivative_apply (b : AffineBasis ι ℝ E) (u : ι → F) (v : E) :
    nodalDerivative b u v = ∑ i, coordDerivative b i v • u i := by
  simp only [nodalDerivative, ContinuousAffineMap.coe_mk_contLinear_eq_linear,
    nodalContinuous, nodal, LinearMap.sum_apply, LinearMap.smulRight_apply,
    coordDerivative_apply]

theorem nodal_hasFDerivAt (b : AffineBasis ι ℝ E) (u : ι → F) (x : E) :
    HasFDerivAt (nodal b u) (nodalDerivative b u) x :=
  (nodalContinuous b u).hasFDerivAt

theorem nodal_fderiv (b : AffineBasis ι ℝ E) (u : ι → F) (x : E) :
    fderiv ℝ (nodal b u) x = nodalDerivative b u := (nodal_hasFDerivAt b u x).fderiv

theorem nodalDerivative_eq_sum (b : AffineBasis ι ℝ E) (u : ι → F) :
    nodalDerivative b u = ∑ i, (coordDerivative b i).smulRight (u i) := by
  ext v
  simp only [nodalDerivative_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply]

theorem nodalDerivative_norm_le (b : AffineBasis ι ℝ E) (u : ι → F) :
    ‖nodalDerivative b u‖ ≤ ∑ i, ‖coordDerivative b i‖ * ‖u i‖ := by
  rw [nodalDerivative_eq_sum]
  exact (norm_sum_le _ _).trans_eq (by
    apply Finset.sum_congr rfl
    intro i _
    exact ContinuousLinearMap.norm_smulRight_apply _ _)

theorem nodalDerivative_sub_firstOrder (b : AffineBasis ι ℝ E) (f : E → F) (x : E)
    (L : E →L[ℝ] F) :
    nodalDerivative b (f ∘ b) - L =
      nodalDerivative b (fun i => f (b i) - f x - L (b i - x)) := by
  have hlin := congrArg (fun A : E →ᵃ[ℝ] F => A.linear) (nodal_sub_firstOrder b f x L)
  ext v
  exact congrArg (fun A : E →ₗ[ℝ] F => A v) hlin

end
end RitzMain.Geometry.AffineInterpolation
