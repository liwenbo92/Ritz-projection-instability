import RitzMain.Geometry.MacroGridComplex
import RitzMain.Geometry.GridReferenceBounds
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
Uniform physical shape bounds for actual grid cells of a finite macro family.

The continuous linear equivalence is constructed from the actual macro affine
equivalence. Its operator norm and inverse norm provide uniform finite-family
bounds before every resolution. The final bounds concern the literal physical
grid-cell hulls and their genuine physicalInradius; no caller-supplied operator
or shape bounds, admissibility, domain geometry, or energy claim is used.
-/

set_option autoImplicit false
open Set
open scoped BigOperators

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- The actual macro linear equivalence is continuous because its source is
finite dimensional. No finite-dimensionality assumption on E is supplied. -/
def macroLinearEquiv (b : AffineBasis (Fin (d + 1)) ℝ E) : (Fin d → ℝ) ≃L[ℝ] E :=
  (macroReferenceEquiv b).linear.toContinuousLinearEquiv

@[simp] theorem macroLinearEquiv_apply (b : AffineBasis (Fin (d + 1)) ℝ E)
    (x : Fin d → ℝ) : macroLinearEquiv b x = (macroReferenceMap b).linear x := rfl

theorem macroReferenceMap_eq_affineLinear (b : AffineBasis (Fin (d + 1)) ℝ E) :
    macroReferenceMap b = affineLinear (macroLinearEquiv b) (b 0) := by
  have hzero : macroReferenceMap b (0 : Fin d → ℝ) = b 0 := by
    simpa only [chainVertex_zero] using macroReferenceMap_chainVertex b (0 : Fin (d + 1))
  apply DFunLike.ext
  intro x
  rw [affineLinear_apply, macroLinearEquiv_apply]
  calc
    macroReferenceMap b x = (macroReferenceMap b).linear x + macroReferenceMap b 0 := by
      simpa only [vadd_eq_add, add_zero] using (macroReferenceMap b).map_vadd (0 : Fin d → ℝ) x
    _ = _ := by rw [hzero]; exact add_comm _ _

/-- Both independently constructed physical bases have exactly the same
vertices, hence are equal as actual full affine bases. -/
theorem macroGridCellBasis_eq_affineImageBasis (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    macroGridCellBasis b n hn v σ =
      affineImageBasis (gridCellBasis n hn v σ) (macroLinearEquiv b) (b 0) := by
  apply DFunLike.coe_injective
  funext i
  rw [macroGridCellBasis_apply, affineImageBasis_apply, ← macroReferenceMap_eq_affineLinear]

theorem macroGridCellBasis_carrier_affineLinear (b : AffineBasis (Fin (d + 1)) ℝ E)
    (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)) :
    convexHull ℝ (range (macroGridCellBasis b n hn v σ)) =
      affineLinear (macroLinearEquiv b) (b 0) '' convexHull ℝ (range (gridCellBasis n hn v σ)) := by
  rw [macroGridCellBasis_eq_affineImageBasis, affineImageBasis_carrier]

/-- A finite family supplies its own positive uniform operator bounds. The
sum-plus-one constants also handle an empty index type. -/
theorem exists_macroLinearEquiv_uniform_bounds {κ : Type*} [Fintype κ]
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ (q : κ) (z : Fin d → ℝ),
      m * ‖z‖ ≤ ‖macroLinearEquiv (bases q) z‖ ∧
        ‖macroLinearEquiv (bases q) z‖ ≤ M * ‖z‖ := by
  classical
  let A : ℝ := 1 + ∑ q : κ, ‖(macroLinearEquiv (bases q)).symm.toContinuousLinearMap‖
  let M : ℝ := 1 + ∑ q : κ, ‖(macroLinearEquiv (bases q)).toContinuousLinearMap‖
  have hsumA : 0 ≤ ∑ q : κ, ‖(macroLinearEquiv (bases q)).symm.toContinuousLinearMap‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hsumM : 0 ≤ ∑ q : κ, ‖(macroLinearEquiv (bases q)).toContinuousLinearMap‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hA : 0 < A := by dsimp only [A]; linarith
  have hM : 0 < M := by dsimp only [M]; linarith
  have hAq : ∀ q : κ, ‖(macroLinearEquiv (bases q)).symm.toContinuousLinearMap‖ ≤ A := by
    intro q
    have hsingle : ‖(macroLinearEquiv (bases q)).symm.toContinuousLinearMap‖ ≤
        ∑ r : κ, ‖(macroLinearEquiv (bases r)).symm.toContinuousLinearMap‖ :=
      Finset.single_le_sum (s := Finset.univ)
        (f := fun r : κ => ‖(macroLinearEquiv (bases r)).symm.toContinuousLinearMap‖)
        (fun r _ => norm_nonneg _) (Finset.mem_univ q)
    dsimp only [A]
    linarith
  have hMq : ∀ q : κ, ‖(macroLinearEquiv (bases q)).toContinuousLinearMap‖ ≤ M := by
    intro q
    have hsingle : ‖(macroLinearEquiv (bases q)).toContinuousLinearMap‖ ≤
        ∑ r : κ, ‖(macroLinearEquiv (bases r)).toContinuousLinearMap‖ :=
      Finset.single_le_sum (s := Finset.univ)
        (f := fun r : κ => ‖(macroLinearEquiv (bases r)).toContinuousLinearMap‖)
        (fun r _ => norm_nonneg _) (Finset.mem_univ q)
    dsimp only [M]
    linarith
  refine ⟨A⁻¹, M, inv_pos.mpr hA, hM, ?_⟩
  intro q z
  have hback : ‖z‖ ≤ A * ‖macroLinearEquiv (bases q) z‖ := by
    calc
      ‖z‖ = ‖(macroLinearEquiv (bases q)).symm (macroLinearEquiv (bases q) z)‖ := by
        rw [ContinuousLinearEquiv.symm_apply_apply]
      _ ≤ ‖(macroLinearEquiv (bases q)).symm.toContinuousLinearMap‖ *
          ‖macroLinearEquiv (bases q) z‖ :=
        (macroLinearEquiv (bases q)).symm.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right (hAq q) (norm_nonneg _)
  constructor
  · calc
      A⁻¹ * ‖z‖ ≤ A⁻¹ * (A * ‖macroLinearEquiv (bases q) z‖) :=
        mul_le_mul_of_nonneg_left hback (inv_nonneg.mpr hA.le)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]
  · exact le_trans ((macroLinearEquiv (bases q)).toContinuousLinearMap.le_opNorm z)
      (mul_le_mul_of_nonneg_right (hMq q) (norm_nonneg z))

/-- Uniform positive physical shape constants are selected before every
macro label and resolution, without assuming operator or inradius bounds. -/
theorem exists_macroGridCell_shape_bounds {κ : Type*} [Fintype κ] [Nontrivial E]
    (bases : κ → AffineBasis (Fin (d + 1)) ℝ E) :
    ∃ a₀ b₀ κ₀ : ℝ, 0 < a₀ ∧ 0 < b₀ ∧ 0 < κ₀ ∧
      ∀ (q : κ) (n : ℕ) (hn : 0 < n) (v : Fin d → Fin n) (σ : Equiv.Perm (Fin d)),
        let P := convexHull ℝ (range (macroGridCellBasis (bases q) n hn v σ))
        P.Nonempty ∧ Bornology.IsBounded P ∧ a₀ * (n : ℝ)⁻¹ ≤ Metric.diam P ∧
          Metric.diam P ≤ b₀ * (n : ℝ)⁻¹ ∧ 0 < physicalInradius P ∧
          Metric.diam P / physicalInradius P ≤ κ₀ := by
  obtain ⟨m, M, hm, hM, hbounds⟩ := exists_macroLinearEquiv_uniform_bounds bases
  obtain ⟨a₀, b₀, κ₀, ha₀, hb₀, hκ₀, hshape⟩ :=
    exists_grid_physical_shape_bounds d (F := E) hm hM
  refine ⟨a₀, b₀, κ₀, ha₀, hb₀, hκ₀, ?_⟩
  intro q n hn v σ
  have hs := hshape n hn v σ (macroLinearEquiv (bases q)) (bases q 0)
    (fun z => (hbounds q z).1) (fun z => (hbounds q z).2)
  simpa only [← macroGridCellBasis_eq_affineImageBasis] using hs

end
end RitzMain.Geometry.OrderedRefinement
