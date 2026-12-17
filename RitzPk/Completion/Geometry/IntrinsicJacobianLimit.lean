import RitzPk.Completion.Geometry.IntrinsicStokesDifferences
import RitzMain.Analysis.LipschitzWeakGradient
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The path sum converges to the actual Jacobian determinant

For each factor both endpoints move as h tends to zero. Express one
edge quotient as the difference of two ray quotients from the original
point. Ordinary differentiability at this one point suffices, with no
control of derivatives at translated points. The output coordinate is
the row and the permuted input direction the column. Expand the
transposed matrix to keep this convention explicit.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Intrinsic
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory
open scoped Classical BigOperators Topology NNReal

variable {d : ℕ}

def jacStepSize (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem jacStepSize_pos (n : ℕ) : 0 < jacStepSize n := by
  unfold jacStepSize
  positivity

theorem jacStepSize_le (n : ℕ) : jacStepSize n ≤ 1 := by
  unfold jacStepSize
  exact (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
    (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

theorem jacStepSize_tendsto : Tendsto jacStepSize atTop (𝓝[≠] (0 : ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall (fun n => (jacStepSize_pos n).ne')⟩

def jacComponents (G : E d → E d) (j : Fin d) (x : E d) : ℝ := G x j

def jacSum (G : E d → E d) (n : ℕ) (x : E d) : ℝ :=
  ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ j, stokesStep (jacComponents G) (jacStepSize n) x σ j

theorem jac_ray_limit (G : E d → E d) (x : E d) (hx : DifferentiableAt ℝ G x)
    (v : E d) (j : Fin d) :
    Tendsto (fun n => (G (x + jacStepSize n • v) j - G x j) / jacStepSize n)
      atTop (𝓝 (fderiv ℝ G x v j)) := by
  let γ := fun t : ℝ => x + t • v
  have hγ : HasDerivAt γ v 0 := by
    simpa only [γ,one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hG : HasFDerivAt G (fderiv ℝ G x) (γ 0) := by simpa [γ] using hx.hasFDerivAt
  let proj := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) j
  have hh : HasDerivAt (fun t : ℝ => G (γ t) j) (fderiv ℝ G x v j) 0 :=
    proj.hasFDerivAt.comp_hasDerivAt 0 (hG.comp_hasDerivAt 0 hγ)
  have hs := (hasDerivAt_iff_tendsto_slope.mp hh).comp jacStepSize_tendsto
  simpa only [Function.comp_def,slope_def_field,γ,zero_smul,add_zero,sub_zero] using hs

theorem jac_step_limit (G : E d → E d) (x : E d) (hx : DifferentiableAt ℝ G x)
    (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    Tendsto (fun n => stokesStep (jacComponents G) (jacStepSize n) x σ j) atTop
      (𝓝 (fderiv ℝ G x (EuclideanSpace.single (σ j) (1 : ℝ)) j)) := by
  let p := stokesPrefix σ j
  let e : E d := EuclideanSpace.single (σ j) (1 : ℝ)
  have h := (jac_ray_limit G x hx (p+e) j).sub (jac_ray_limit G x hx p j)
  simpa only [← sub_div,sub_sub_sub_cancel_right,map_add,PiLp.add_apply,
    add_sub_cancel_left,p,e,stokesStep,jacComponents] using h

theorem jac_det_formula (A : E d →L[ℝ] E d) :
    A.det = ∑ σ : Equiv.Perm (Fin d), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ j, A (EuclideanSpace.single (σ j) (1 : ℝ)) j := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let B := LinearMap.toMatrix b b A.toLinearMap
  have hentry (i j : Fin d) : B i j = A (EuclideanSpace.single j (1 : ℝ)) i := by
    simp only [B,LinearMap.toMatrix_apply,b,OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr,OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply] <;> rfl
  calc
    A.det = B.det := (LinearMap.det_toMatrix b A.toLinearMap).symm
    _ = (Matrix.transpose B).det := (Matrix.det_transpose B).symm
    _ = _ := by rw [Matrix.det_apply'] <;> simp only [Matrix.transpose_apply,hentry]

theorem jac_sum_limit (G : E d → E d) {L : ℝ≥0} (hG : LipschitzWith L G) :
    ∀ᵐ x ∂volume, Tendsto (fun n => jacSum G n x) atTop (𝓝 (fderiv ℝ G x).det) := by
  filter_upwards [hG.ae_differentiableAt (μ := volume)] with x hx
  rw [jac_det_formula]
  unfold jacSum
  apply tendsto_finsetSum
  intro σ _
  apply tendsto_const_nhds.mul
  apply tendsto_finsetProd
  exact fun j _ => jac_step_limit G x hx σ j

end RitzPk.Completion.Geometry.Intrinsic
