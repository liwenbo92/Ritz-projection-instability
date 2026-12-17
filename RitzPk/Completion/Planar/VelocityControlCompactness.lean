import RitzPk.Completion.Planar.PhysicalMinimizerMaps
import RitzPk.Completion.Planar.VelocityUniformControl

/-!
# One subsequence of the complete actual minimizing-control map

The actual stationary lift is linear in the complete root state.
Uniform tail bounds therefore control one finite matrix of its whole
normalized central-velocity map. Compactness selects that matrix
before any root x is quantified, and reconstructs a genuine linear
limit in the original constrained state space.

This is actual control compactness, separate from cap compactness.
The limiting F constraint is a further consequence of the paid
characteristic mismatch, established in the next module.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set Filter
open scoped BigOperators Classical Topology

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

private theorem operator_subsequence_of_eventual_bound
    {X : Type} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (D : RealAction X) (hd : actionPositive D) (hs : actionSymmetric D)
    (T : ℕ → Module.End ℝ X) (B : ℝ)
    (hbound : ∀ᶠ j in atTop, ∀ x, D (T j x) (T j x) ≤ B*D x x) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧ ∃ M : Module.End ℝ X,
      ∀ x (L : X →ₗ[ℝ] ℝ), Tendsto (fun j => L (T (sigma j) x)) atTop (𝓝 (L (M x))) := by
  let b := Module.finBasis ℝ X
  let I := Fin (Module.finrank ℝ X)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.1 hbound
  let matrix : ℕ → (I × I) → ℝ := fun j ij => b.repr (T (N+j) (b ij.1)) ij.2
  let radius : I → ℝ := fun i => positiveFunctionalRadius D hd (b.coord i)
  let bound : (I × I) → ℝ := fun ij => radius ij.2*Real.sqrt (B*D (b ij.1) (b ij.1))
  have hentry (j : ℕ) (ij : I × I) : |matrix j ij| ≤ bound ij := by
    have h := positiveFunctional_bound D hd hs
      (b.coord ij.2) (T (N+j) (b ij.1))
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hN (N+j) (by omega) (b ij.1)))
      (positiveFunctionalRadius_nonneg _ _ _))
  have hmem (j : ℕ) : matrix j ∈ Icc (-bound) bound :=
    ⟨fun ij => (abs_le.mp (hentry j ij)).1,fun ij => (abs_le.mp (hentry j ij)).2⟩
  obtain ⟨a,ha,tau,htau,hlimit⟩ :=
    (isCompact_Icc : IsCompact (Icc (-bound) bound)).tendsto_subseq hmem
  let sigma : ℕ → ℕ := fun j => N+tau j
  have hsigma : StrictMono sigma := fun i j hij => Nat.add_lt_add_left (htau hij) N
  let M : Module.End ℝ X := {
    toFun := fun x => ∑ i : I, b.repr x i • (∑ l : I, a (i,l) • b l)
    map_add' := by
      intro x y
      simp only [map_add,Finsupp.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro c x
      simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,mul_assoc,RingHom.id_apply] }
  have hcoeff (i l : I) : Tendsto (fun j => b.repr (T (sigma j) (b i)) l)
      atTop (𝓝 (a (i,l))) :=
    ((continuous_apply (i,l)).tendsto a).comp hlimit
  refine ⟨sigma,hsigma,M,?_⟩
  intro x L
  have hexpand (j : ℕ) : L (T (sigma j) x)=
      ∑ i : I, ∑ l : I, b.repr x i*b.repr (T (sigma j) (b i)) l*L (b l) := by
    conv_lhs => rw [← b.sum_repr x]
    simp only [map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i hi
    conv_lhs => rw [← b.sum_repr (T (sigma j) (b i))]
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,mul_assoc]
    rfl
  have hsum : Tendsto
      (fun j => ∑ i : I, ∑ l : I, b.repr x i*b.repr (T (sigma j) (b i)) l*L (b l))
      atTop (𝓝 (∑ i : I, ∑ l : I, b.repr x i*a (i,l)*L (b l))) := by
    apply tendsto_finsetSum
    intro i hi
    apply tendsto_finsetSum
    intro l hl
    exact ((hcoeff i l).const_mul (b.repr x i)).mul_const (L (b l))
  have hlim : L (M x)=∑ i : I, ∑ l : I, b.repr x i*a (i,l)*L (b l) := by
    change L (∑ i : I, b.repr x i • (∑ l : I, a (i,l) • b l))=_
    simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,mul_assoc]
  simpa only [hexpand,hlim] using hsum

/-- Compactness of one complete finite matrix of actual state maps.
The limit lands in the original state by finite linear combinations of
an actual basis, not arbitrary ambient coefficient tuples. -/
theorem stateOperator_subsequence_of_eventual_bound
    (T : ℕ → Module.End ℝ (PlanarState k alpha)) (B : ℝ)
    (hbound : ∀ᶠ j in atTop, ∀ x, stateSq (T j x) ≤ B*stateSq x) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∃ M : Module.End ℝ (PlanarState k alpha),
        ∀ x, StateConverges (fun j => T (sigma j) x) (M x) := by
  obtain ⟨sigma,hstrict,M,hconv⟩ := operator_subsequence_of_eventual_bound
    (X := PlanarState k alpha) (trialStateCoefficientAction k alpha)
    trialStateCoefficientAction_positive trialStateCoefficientAction_symmetric T B
    (by simpa only [trialStateCoefficientAction_diagonal] using hbound)
  refine ⟨sigma,hstrict,M,?_⟩
  intro x block exponent
  exact hconv x ((LinearMap.proj (block,exponent)).comp (stateCoefficientMap k alpha))

/-- The original actual minimizers have one full linear-map
subsequence after the weighted all-field estimate, before every x. -/
theorem normalizedMinimizer_controls_subsequence (hk : 0 < k)
    (C : PreparedPhysicalCaps (alpha := alpha) hk)
    (hlower : ∀ j x (U : (C.sequence.model j).geometry.Gauge (C.sequence.model j).traceGeometry k),
      ((C.sequence.model j).response k hk).root U=(C.sequence.model j).normalizedRoot hk x →
      (C.sequence.model j).normalizedLeadingMinimum hk U ≤
        (1+physicalSequenceScale j)*(((C.sequence.parameters j).u/(C.sequence.parameters j).epsilon)*
          ((C.sequence.model j).response k hk).bare U U)+physicalSequenceScale j*stateSq x) :
    ∃ sigma : ℕ → ℕ, StrictMono sigma ∧
      ∃ M : Module.End ℝ (PlanarState k alpha),
        ∀ x, StateConverges (fun j => (C.sequence.model (sigma j)).normalizedCentralVelocity hk x
          ((C.sequence.model (sigma j)).normalizedMinimizer hk x)) (M x) := by
  obtain ⟨B,hB,hbound⟩ := normalizedMinimizer_eventual_uniform_bounds hk C hlower
  have hvelocity : ∀ᶠ j in atTop, ∀ x,
      stateSq ((C.sequence.model j).normalizedMinimizerVelocityLinear hk x) ≤ B*stateSq x := by
    filter_upwards [hbound] with j hj
    intro x
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hj x).2
  exact stateOperator_subsequence_of_eventual_bound
    (fun j => (C.sequence.model j).normalizedMinimizerVelocityLinear hk) B hvelocity

end RitzPk.Completion.Planar
