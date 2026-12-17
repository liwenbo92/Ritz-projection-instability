import RitzPk.Completion.Planar.VelocityTrialInput
import RitzPk.Completion.Planar.StateCoefficientModel
import RitzPk.Completion.Planar.BellmanBase

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ}

private def middleInclusion (X : Type) [AddCommGroup X] [Module ℝ X] :
    X →ₗ[ℝ] X × X × ℝ where
  toFun v := (0,v,0)
  map_add' v w := by simp
  map_smul' c v := by simp

def velocityInputVelocityInclusion : PlanarState k alpha →ₗ[ℝ] VelocityTrialInput k alpha :=
  middleInclusion (PlanarState k alpha)

private theorem tripleLinear_apply {X : Type} [AddCommGroup X] [Module ℝ X]
    (L : (X × X × ℝ) →ₗ[ℝ] ℝ) (x w : X) (a : ℝ) :
    L (x,w,a)=L (x,0,0)+(L.comp (middleInclusion X)) w+a*L (0,0,1) := by
  have he : (x,w,a) = (x,0,0)+(0,w,0)+a • ((0,0,1) : X × X × ℝ) := by
    ext <;> simp
  rw [he,map_add,map_add,map_smul]
  rfl

theorem velocityInputLinear_tendsto
    (L : VelocityTrialInput k alpha →ₗ[ℝ] ℝ) (x : PlanarState k alpha)
    (v : ℕ → PlanarState k alpha) (v0 : PlanarState k alpha) (hv : StateConverges v v0)
    (c : ℕ → ℝ) (c0 : ℝ) (hc : Tendsto c atTop (𝓝 c0)) :
    Tendsto (fun j => L (x,v j,c j)) atTop (𝓝 (L (x,v0,c0))) := by
  have hsplit (w : PlanarState k alpha) (a : ℝ) :
      L (x,w,a)=L (x,0,0)+(L.comp velocityInputVelocityInclusion) w+a*L (0,0,1) :=
    tripleLinear_apply (X := PlanarState k alpha) L x w a
  have h := ((tendsto_const_nhds (x := L (x,0,0))).add
    (stateLinear_tendsto (L.comp velocityInputVelocityInclusion) v v0 hv)).add
      (hc.mul_const (L (0,0,1)))
  have heq : (fun j => L (x,v j,c j)) =
      fun j => L (x,0,0)+(L.comp velocityInputVelocityInclusion) (v j)+c j*L (0,0,1) :=
    funext fun j => hsplit (v j) (c j)
  rw [heq,hsplit v0 c0]
  exact h

private theorem action_moving_of_linear {X : Type} [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] (A : ℕ → RealAction X) (P : RealAction X)
    (hA : ∀ w y, Tendsto (fun j => A j w y) atTop (𝓝 (P w y)))
    (v : ℕ → X) (v0 : X)
    (hv : ∀ L : X →ₗ[ℝ] ℝ, Tendsto (fun j => L (v j)) atTop (𝓝 (L v0))) :
    Tendsto (fun j => A j (v j) (v j)) atTop (𝓝 (P v0 v0)) := by
  let b := Module.finBasis ℝ X
  have hcoord (i : Fin (Module.finrank ℝ X)) :
      Tendsto (fun j => b.repr (v j) i) atTop (𝓝 (b.repr v0 i)) :=
    hv (b.coord i)
  simp_rw [action_basis_expand b]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro l _
  exact ((hcoord i).mul (hcoord l)).mul (hA (b i) (b l))

theorem velocityInputAction_moving_tendsto
    (A : ℕ → RealAction (VelocityTrialInput k alpha))
    (P : RealAction (VelocityTrialInput k alpha))
    (hA : ∀ w y, Tendsto (fun j => A j w y) atTop (𝓝 (P w y)))
    (x : PlanarState k alpha) (v : ℕ → PlanarState k alpha)
    (v0 : PlanarState k alpha) (hv : StateConverges v v0)
    (c : ℕ → ℝ) (c0 : ℝ) (hc : Tendsto c atTop (𝓝 c0)) :
    Tendsto (fun j => A j (x,v j,c j) (x,v j,c j)) atTop (𝓝 (P (x,v0,c0) (x,v0,c0))) := by
  exact action_moving_of_linear (X := VelocityTrialInput k alpha) A P hA
    (fun j => (x,v j,c j)) (x,v0,c0) fun L =>
    velocityInputLinear_tendsto L x v v0 hv c c0 hc

/-- Complete state convergence suffices for a moving cap pairing.
The same finite matrix limit is used for all coefficients. -/
theorem stateAction_converging_right
    (A : ℕ → RealAction (PlanarState k alpha)) (P : RealAction (PlanarState k alpha))
    (hA : ∀ x y, Tendsto (fun j => A j x y) atTop (𝓝 (P x y)))
    (x : PlanarState k alpha) (v : ℕ → PlanarState k alpha)
    (v0 : PlanarState k alpha) (hv : StateConverges v v0) :
    Tendsto (fun j => A j x (v j)) atTop (𝓝 (P x v0)) := by
  have hsum := tendsto_finsetSum Finset.univ (fun i (_ : i ∈ (Finset.univ : Finset (StateCoefficientIndex k))) =>
    (hv i.1 i.2).mul (hA x (stateCoefficientGenerator k alpha i)))
  simpa only [← stateLinear_expand] using! hsum

end RitzPk.Completion.Planar
