import RitzPk.Completion.Planar.StateCoefficientModel
import RitzPk.Response.RelativeConvergence
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open Set Filter
open scoped BigOperators Topology Classical

variable {k : ℕ} {alpha : ℝ}

abbrev StateMatrixIndex (k : ℕ) := StateCoefficientIndex k × StateCoefficientIndex k

def stateMatrixPair (a : StateMatrixIndex k → ℝ) (x y : PlanarState k alpha) : ℝ :=
  ∑ i : StateCoefficientIndex k, ∑ j : StateCoefficientIndex k,
    stateCoefficient x i.1 i.2 * stateCoefficient y j.1 j.2 * a (i,j)

/-- Entrywise convergence of the entire finite matrix gives convergence
on every actual pair of states along the same index map. -/
theorem stateMatrixPair_tendsto (A : ℕ → RealAction (PlanarState k alpha))
    (a : StateMatrixIndex k → ℝ) (σ : ℕ → ℕ)
    (h : ∀ i j : StateCoefficientIndex k, Tendsto
      (fun n => A (σ n) (stateCoefficientGenerator k alpha i)
        (stateCoefficientGenerator k alpha j)) atTop (𝓝 (a (i,j))))
    (x y : PlanarState k alpha) :
    Tendsto (fun n => A (σ n) x y) atTop (𝓝 (stateMatrixPair a x y)) := by
  have he : (fun n => A (σ n) x y) = fun n =>
      ∑ i : StateCoefficientIndex k, ∑ j : StateCoefficientIndex k,
        stateCoefficient x i.1 i.2 * stateCoefficient y j.1 j.2 *
          A (σ n) (stateCoefficientGenerator k alpha i)
            (stateCoefficientGenerator k alpha j) := by
    funext n
    exact stateAction_expand (A (σ n)) x y
  rw [he]
  unfold stateMatrixPair
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetSum
  intro j hj
  exact (h i j).const_mul
    (stateCoefficient x i.1 i.2 * stateCoefficient y j.1 j.2)

/-- The scalar matrix limit defines a bilinear action by uniqueness of
limits of the original bilinear actions.  No independence of the
ambient coefficient generators is silently required. -/
def stateMatrixLimitAction (A : ℕ → RealAction (PlanarState k alpha))
    (a : StateMatrixIndex k → ℝ) (σ : ℕ → ℕ)
    (h : ∀ i j : StateCoefficientIndex k, Tendsto
      (fun n => A (σ n) (stateCoefficientGenerator k alpha i)
        (stateCoefficientGenerator k alpha j)) atTop (𝓝 (a (i,j)))) :
    RealAction (PlanarState k alpha) where
  toFun x :=
    { toFun := stateMatrixPair a x
      map_add' y z := by
        apply tendsto_nhds_unique (stateMatrixPair_tendsto A a σ h x (y+z))
        simpa only [map_add] using
          (stateMatrixPair_tendsto A a σ h x y).add
            (stateMatrixPair_tendsto A a σ h x z)
      map_smul' r y := by
        apply tendsto_nhds_unique (stateMatrixPair_tendsto A a σ h x (r • y))
        simpa only [map_smul,smul_eq_mul,RingHom.id_apply] using
          (stateMatrixPair_tendsto A a σ h x y).const_mul r }
  map_add' x y := by
    apply LinearMap.ext; intro z
    apply tendsto_nhds_unique (stateMatrixPair_tendsto A a σ h (x+y) z)
    simpa only [map_add,LinearMap.add_apply] using!
      (stateMatrixPair_tendsto A a σ h x z).add
        (stateMatrixPair_tendsto A a σ h y z)
  map_smul' r x := by
    apply LinearMap.ext; intro y
    apply tendsto_nhds_unique (stateMatrixPair_tendsto A a σ h (r • x) y)
    simpa only [map_smul,LinearMap.smul_apply,smul_eq_mul,RingHom.id_apply] using!
      (stateMatrixPair_tendsto A a σ h x y).const_mul r

/-- A common PSD upper action bounds every complete matrix entry by
the literal Cauchy--Schwarz bound.  V need not be positive definite. -/
theorem action_entry_abs_le_of_upper
    (A V : RealAction (PlanarState k alpha)) (hs : actionSymmetric A)
    (hp : actionPSD A) (hV : actionPSD V) (hle : actionLE A V)
    (x y : PlanarState k alpha) : |A x y| ≤ Real.sqrt (V x x * V y y) := by
  apply abs_le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (mul_nonneg (hV x) (hV y))]
  exact (action_cauchy_sq A hs hp x y).trans
    (mul_le_mul (hle x) (hle y) (hp y) (hV x))

/-- One subsequence for the complete cap action, selected before every
state pair.  It preserves symmetry, PSD and the original supersolution
bound.  It does not provide physical lower/recovery inequalities or
convergence of any minimizing state or velocity. -/
theorem exists_stateAction_subsequence
    (A : ℕ → RealAction (PlanarState k alpha))
    (V : RealAction (PlanarState k alpha)) (hV : actionPSD V)
    (hs : ∀ n, actionSymmetric (A n)) (hp : ∀ n, actionPSD (A n))
    (hle : ∀ n, actionLE (A n) V) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ P : RealAction (PlanarState k alpha),
      actionSymmetric P ∧ actionPSD P ∧ actionLE P V ∧
      ∀ x y, Tendsto (fun n => A (σ n) x y) atTop (𝓝 (P x y)) := by
  let matrix : ℕ → StateMatrixIndex k → ℝ := fun n ij =>
    A n (stateCoefficientGenerator k alpha ij.1) (stateCoefficientGenerator k alpha ij.2)
  let bound : StateMatrixIndex k → ℝ := fun ij =>
    Real.sqrt (V (stateCoefficientGenerator k alpha ij.1) (stateCoefficientGenerator k alpha ij.1) *
      V (stateCoefficientGenerator k alpha ij.2) (stateCoefficientGenerator k alpha ij.2))
  have hmem (n : ℕ) : matrix n ∈ Icc (-bound) bound := by
    constructor
    · intro ij
      exact (abs_le.mp (action_entry_abs_le_of_upper (A n) V
        (hs n) (hp n) hV (hle n) _ _)).1
    · intro ij
      exact (abs_le.mp (action_entry_abs_le_of_upper (A n) V
        (hs n) (hp n) hV (hle n) _ _)).2
  obtain ⟨a,ha,σ,hσ,hlimit⟩ :=
    (isCompact_Icc : IsCompact (Icc (-bound) bound)).tendsto_subseq hmem
  have hcoeff (i j : StateCoefficientIndex k) : Tendsto
      (fun n => A (σ n) (stateCoefficientGenerator k alpha i)
        (stateCoefficientGenerator k alpha j)) atTop (𝓝 (a (i,j))) := by
    exact ((continuous_apply (i,j)).tendsto a).comp hlimit
  let P := stateMatrixLimitAction A a σ hcoeff
  have hpair (x y : PlanarState k alpha) :
      Tendsto (fun n => A (σ n) x y) atTop (𝓝 (P x y)) :=
    stateMatrixPair_tendsto A a σ hcoeff x y
  refine ⟨σ,hσ,P,?_,?_,?_,hpair⟩
  · intro x y
    apply tendsto_nhds_unique (hpair x y)
    simpa only [hs _ y x] using hpair y x
  · intro x
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hpair x x)
      (Eventually.of_forall (fun n => hp (σ n) x))
  · intro x
    exact le_of_tendsto_of_tendsto (hpair x x) tendsto_const_nhds
      (Eventually.of_forall (fun n => hle (σ n) x))

end RitzPk.Completion.Planar
