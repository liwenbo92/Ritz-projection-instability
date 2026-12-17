import RitzPk.Completion.Planar.FiniteTrialLinear
import RitzPk.Completion.Planar.StateCoefficientModel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {k d : ℕ} {alpha : ℝ}

theorem statePolynomial_compact_bound
    (L : PlanarState k alpha →ₗ[ℝ] totalDegreeSpace d k)
    (K : Set (E d)) (hK : IsCompact K) (hKne : K.Nonempty) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : PlanarState k alpha, ∀ z ∈ K,
      |(L x).val z| ≤ C*Real.sqrt (stateSq x) := by
  let f : E d → ℝ := fun z => ∑ i : StateCoefficientIndex k,
    |(L (stateCoefficientGenerator k alpha i)).val z|
  have hf : Continuous f := continuous_finsetSum _ (fun i _ =>
    (totalDegree_contDiff (L (stateCoefficientGenerator k alpha i)).property).continuous.abs)
  obtain ⟨z₀,hz₀,hmax⟩ := hK.exists_isMaxOn hKne hf.continuousOn
  refine ⟨max 1 (f z₀),le_max_left _ _,?_⟩
  intro x z hz
  let eval : PlanarState k alpha →ₗ[ℝ] ℝ := {
    toFun := fun y => (L y).val z
    map_add' y w := by rw [map_add]; rfl
    map_smul' c y := by rw [map_smul]; rfl }
  have he : (L x).val z=∑ i : StateCoefficientIndex k,
      stateCoefficient x i.1 i.2*(L (stateCoefficientGenerator k alpha i)).val z :=
    stateLinear_expand eval x
  rw [he]
  calc
    _ ≤ ∑ i : StateCoefficientIndex k,
        |stateCoefficient x i.1 i.2*(L (stateCoefficientGenerator k alpha i)).val z| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : StateCoefficientIndex k,
        Real.sqrt (stateSq x) * |(L (stateCoefficientGenerator k alpha i)).val z| := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (stateCoefficient_abs_le x i) (abs_nonneg _)
    _ = Real.sqrt (stateSq x)*f z := by rw [Finset.mul_sum]
    _ ≤ Real.sqrt (stateSq x)*max 1 (f z₀) :=
      mul_le_mul_of_nonneg_left ((hmax hz).trans (le_max_right _ _)) (Real.sqrt_nonneg _)
    _ = _ := mul_comm _ _

theorem lineValue_hasDerivAt (q : totalDegreeSpace 1 k) (t : ℝ) :
    HasDerivAt (lineValue q) (lineValue (lineDerivative q) t) t :=
  ((totalDegree_contDiff q.property).differentiable
    (by simp) (linePoint t)).hasFDerivAt.comp_hasDerivAt t (linePoint_hasDerivAt t)

theorem stateLineDerivative_unit_bound
    (L : PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : PlanarState k alpha, ∀ t ∈ Icc (0:ℝ) 1,
      |lineValue (lineDerivative (L x)) t| ≤ C*Real.sqrt (stateSq x) := by
  have hline : Continuous linePoint := continuous_iff_continuousAt.mpr
    (fun t => (linePoint_hasDerivAt t).continuousAt)
  obtain ⟨C,hC,hbound⟩ := statePolynomial_compact_bound
    ((lineDerivativeLinear k).comp L) (linePoint '' Icc (0:ℝ) 1)
    (isCompact_Icc.image hline) ⟨linePoint 0,0,by norm_num,rfl⟩
  exact ⟨C,hC,fun x t ht => hbound x (linePoint t) ⟨t,ht,rfl⟩⟩

theorem stateLine_unit_lipschitz
    (L : PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : PlanarState k alpha, ∀ s ∈ Icc (0:ℝ) 1,
      ∀ t ∈ Icc (0:ℝ) 1,
        |lineValue (L x) t-lineValue (L x) s| ≤
          C*Real.sqrt (stateSq x) * |t-s| := by
  obtain ⟨C,hC,hbound⟩ := stateLineDerivative_unit_bound L
  refine ⟨C,hC,?_⟩
  intro x s hs t ht
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (lineValue_hasDerivAt (L x) z).hasDerivWithinAt)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hbound x z hz) hs ht
  simpa only [Real.norm_eq_abs] using h

theorem literalCollarDeviationLinear_parameter_independence (hk : 0 < k)
    (strip : FullStripLift k) (p q : Parameters) (hu : p.u=q.u) (heta : p.eta=q.eta)
    (e : Fin 4) :
    literalCollarDeviationLinear hk strip alpha p e=
      literalCollarDeviationLinear hk strip alpha q e := by
  rcases p with ⟨u,eta,zeta,epsilon⟩
  rcases q with ⟨v,theta,xi,delta⟩
  change u=v at hu
  change eta=theta at heta
  subst v
  subst theta
  rfl

/-- The deviation bound is fixed after u,eta, before either later width.
It holds on every point of either complete reference triangle. -/
theorem literalCollarDeviation_uniform_bound (hk : 0 < k) (strip : FullStripLift k)
    (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ x : PlanarState k alpha, ∀ e : Fin 4, ∀ i : Fin 2, ∀ z ∈ stripCell i,
        |((literalCollarDeviationLinear hk strip alpha p e x).val i).val z| ≤
          C*Real.sqrt (stateSq x) := by
  let q : Parameters := ⟨u,eta,0,0⟩
  have hlocal (a : Fin 4 × Fin 2) : ∃ C : ℝ, 1 ≤ C ∧
      ∀ x : PlanarState k alpha, ∀ z ∈ stripCell a.2,
        |((literalCollarDeviationLinear hk strip alpha q a.1 x).val a.2).val z| ≤
          C*Real.sqrt (stateSq x) :=
    statePolynomial_compact_bound
      ((stripCellPolynomialLinear k a.2).comp (literalCollarDeviationLinear hk strip alpha q a.1))
      (stripCell a.2) (stripCell_isCompact a.2)
      ⟨stripReferenceVertices a.2 0,stripReferenceVertices_mem a.2 0⟩
  choose C hC hbound using hlocal
  let B : ℝ := ∑ a : Fin 4 × Fin 2, C a
  have hle (a : Fin 4 × Fin 2) : C a ≤ B :=
    Finset.single_le_sum (fun b _ => (show (0:ℝ) ≤ 1 by norm_num).trans (hC b))
      (Finset.mem_univ a)
  refine ⟨B,(hC (0,0)).trans (hle (0,0)),?_⟩
  intro p hp heta x e i z hz
  rw [literalCollarDeviationLinear_parameter_independence hk strip p q hp heta e]
  exact (hbound (e,i) x z hz).trans
    (mul_le_mul_of_nonneg_right (hle (e,i)) (Real.sqrt_nonneg _))

end RitzPk.Completion.Planar
