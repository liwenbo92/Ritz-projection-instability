import RitzPk.Completion.Planar.Controls
import Mathlib.LinearAlgebra.Basis.VectorSpace

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open Filter
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ}

abbrev StateCoefficientIndex (k : ℕ) := Fin 4 × Exponent 1 k

def stateCoefficientMap (k : ℕ) (alpha : ℝ) :
    PlanarState k alpha →ₗ[ℝ] (StateCoefficientIndex k → ℝ) where
  toFun x i := stateCoefficient x i.1 i.2
  map_add' x y := by
    funext i
    rcases i with ⟨block,a⟩
    fin_cases block <;> simp [stateCoefficient, map_add]
  map_smul' c x := by
    funext i
    rcases i with ⟨block,a⟩
    fin_cases block <;> simp [stateCoefficient, map_smul, smul_eq_mul]

theorem stateCoefficientMap_injective : Function.Injective (stateCoefficientMap k alpha) := by
  intro x y h
  apply stateCoefficient_ext
  intro block a
  exact congrFun h (block,a)

theorem stateCoefficientMap_ker : LinearMap.ker (stateCoefficientMap k alpha) = ⊥ :=
  LinearMap.ker_eq_bot'.mpr (fun x hx =>
    stateCoefficientMap_injective (k := k) (alpha := alpha) (hx.trans (map_zero _).symm))

def stateCoefficientSection (k : ℕ) (alpha : ℝ) :
    (StateCoefficientIndex k → ℝ) →ₗ[ℝ] PlanarState k alpha :=
  LinearMap.leftInverse (K := ℝ) (V := PlanarState k alpha) (V' := StateCoefficientIndex k → ℝ)
    (stateCoefficientMap k alpha)

@[simp] theorem stateCoefficientSection_map (x : PlanarState k alpha) :
    stateCoefficientSection k alpha (stateCoefficientMap k alpha x) = x :=
  LinearMap.leftInverse_apply_of_inj (K := ℝ) (V := PlanarState k alpha)
    (V' := StateCoefficientIndex k → ℝ) (f := stateCoefficientMap k alpha)
    (stateCoefficientMap_ker (alpha := alpha) (k := k)) x

def stateCoefficientGenerator (k : ℕ) (alpha : ℝ) (i : StateCoefficientIndex k) :
    PlanarState k alpha := stateCoefficientSection k alpha (Pi.single i 1)

/-- Exact finite reconstruction; independence of the redundant ambient
generators is not required or asserted. -/
theorem stateCoefficient_reconstruct (x : PlanarState k alpha) :
    (∑ i : StateCoefficientIndex k,
      stateCoefficient x i.1 i.2 • stateCoefficientGenerator k alpha i) = x := by
  have hcoord : (∑ i : StateCoefficientIndex k,
      stateCoefficient x i.1 i.2 • (Pi.single i 1 : StateCoefficientIndex k → ℝ)) =
      stateCoefficientMap k alpha x := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, stateCoefficientMap]
  calc
    _ = stateCoefficientSection k alpha
        (∑ i : StateCoefficientIndex k,
          stateCoefficient x i.1 i.2 • (Pi.single i 1 : StateCoefficientIndex k → ℝ)) := by
      simp only [map_sum, map_smul, stateCoefficientGenerator]
    _ = stateCoefficientSection k alpha (stateCoefficientMap k alpha x) := congrArg _ hcoord
    _ = x := stateCoefficientSection_map x

theorem stateLinear_expand (L : PlanarState k alpha →ₗ[ℝ] ℝ)
    (x : PlanarState k alpha) :
    L x = ∑ i : StateCoefficientIndex k,
      stateCoefficient x i.1 i.2 * L (stateCoefficientGenerator k alpha i) := by
  conv_lhs => rw [← stateCoefficient_reconstruct x]
  simp only [map_sum, map_smul, smul_eq_mul]

theorem stateAction_expand_left (A : RealAction (PlanarState k alpha))
    (x y : PlanarState k alpha) :
    A x y = ∑ i : StateCoefficientIndex k,
      stateCoefficient x i.1 i.2 * A (stateCoefficientGenerator k alpha i) y :=
  stateLinear_expand (A.flip y) x

theorem stateAction_expand (A : RealAction (PlanarState k alpha))
    (x y : PlanarState k alpha) :
    A x y = ∑ i : StateCoefficientIndex k, ∑ j : StateCoefficientIndex k,
      stateCoefficient x i.1 i.2 * stateCoefficient y j.1 j.2 *
        A (stateCoefficientGenerator k alpha i) (stateCoefficientGenerator k alpha j) := by
  rw [stateAction_expand_left]
  apply Finset.sum_congr rfl
  intro i hi
  rw [stateLinear_expand (A (stateCoefficientGenerator k alpha i)), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem stateCoefficient_abs_le (x : PlanarState k alpha)
    (i : StateCoefficientIndex k) :
    |stateCoefficient x i.1 i.2| ≤ Real.sqrt (stateSq x) := by
  apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (stateSq_nonneg x)]
  exact stateCoefficient_square_le x i.1 i.2

/-- Coordinatewise convergence on the complete finite state implies
convergence of every scalar linear functional, using the same sequence. -/
theorem stateLinear_tendsto (L : PlanarState k alpha →ₗ[ℝ] ℝ)
    (x : ℕ → PlanarState k alpha) (y : PlanarState k alpha)
    (hx : ∀ block a, Tendsto (fun j => stateCoefficient (x j) block a) atTop
      (𝓝 (stateCoefficient y block a))) :
    Tendsto (fun j => L (x j)) atTop (𝓝 (L y)) := by
  have he : (fun j => L (x j)) = fun j =>
      ∑ i : StateCoefficientIndex k,
        stateCoefficient (x j) i.1 i.2 * L (stateCoefficientGenerator k alpha i) := by
    funext j
    exact stateLinear_expand L (x j)
  rw [he, stateLinear_expand L y]
  apply tendsto_finsetSum
  intro i hi
  exact (hx i.1 i.2).mul_const _

/-- A bounded complete state may move without converging. Finite
coefficient convergence of the functionals still controls its pairing. -/
theorem stateLinear_moving_zero
    (L : ℕ → PlanarState k alpha →ₗ[ℝ] ℝ)
    (x : ℕ → PlanarState k alpha) (C : ℝ)
    (hx : ∀ j, stateSq (x j) ≤ C)
    (hL : ∀ i : StateCoefficientIndex k,
      Tendsto (fun j => L j (stateCoefficientGenerator k alpha i)) atTop (𝓝 0)) :
    Tendsto (fun j => L j (x j)) atTop (𝓝 0) := by
  have hterm (i : StateCoefficientIndex k) :
      Tendsto (fun j => stateCoefficient (x j) i.1 i.2 *
        L j (stateCoefficientGenerator k alpha i)) atTop (𝓝 0) := by
    have hb (j : ℕ) : ‖stateCoefficient (x j) i.1 i.2 *
        L j (stateCoefficientGenerator k alpha i)‖ ≤
        Real.sqrt C * ‖L j (stateCoefficientGenerator k alpha i)‖ := by
      rw [norm_mul, Real.norm_eq_abs (stateCoefficient (x j) i.1 i.2)]
      exact mul_le_mul_of_nonneg_right
        ((stateCoefficient_abs_le (x j) i).trans (Real.sqrt_le_sqrt (hx j))) (norm_nonneg _)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) hb
    simpa only [norm_zero, mul_zero] using (hL i).norm.const_mul (Real.sqrt C)
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => hterm i)
  simpa only [← stateLinear_expand, Finset.sum_const_zero] using hsum

theorem stateAction_moving_difference_zero
    (A : ℕ → RealAction (PlanarState k alpha)) (P : RealAction (PlanarState k alpha))
    (x : ℕ → PlanarState k alpha) (y : PlanarState k alpha) (C : ℝ)
    (hx : ∀ j, stateSq (x j) ≤ C)
    (hA : ∀ z, Tendsto (fun j => A j z y) atTop (𝓝 (P z y))) :
    Tendsto (fun j => A j (x j) y-P (x j) y) atTop (𝓝 0) := by
  apply stateLinear_moving_zero (fun j => (A j).flip y-P.flip y) x C hx
  intro i
  simpa only [LinearMap.sub_apply, LinearMap.flip_apply, sub_self] using
    (hA (stateCoefficientGenerator k alpha i)).sub_const
      (P (stateCoefficientGenerator k alpha i) y)

end RitzPk.Completion.Planar
