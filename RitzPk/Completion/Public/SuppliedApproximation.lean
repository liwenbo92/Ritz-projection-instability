import RitzPk.Completion.Core.ExceptionalClusterNodalBounds
import RitzPk.Completion.Public.WeightedMappedApproximation
import RitzPk.Completion.Core.NormalizedInverseBounds
import RitzPk.Completion.Geometry.NormalizedReferenceGeometry
import RitzPk.Completion.Public.ShrinkingBallApproximation
import RitzPk.Completion.Core.CoordinateNecessityBuffer
import RitzPk.Completion.Core.InverseNeighborSummation

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter MeasureTheory Metric
open scoped Topology ENNReal BigOperators

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Multiindices of the complete degree-k simplex node set. -/
abbrev SimplexNode (d k : ℕ) :=
  {a : Fin (d+1) → Fin (k+1) // ∑ i, (a i).val = k}

def simplexNodePoint {D : TopologicalSpace.Opens (E d)} (M : MappedMesh D)
    (k : ℕ) (i : Fin M.n) (a : SimplexNode d k) : E d :=
  (k : ℝ)⁻¹ • ∑ t, ((a.val t).val : ℝ) • M.vertices i t

/-- Complete conventional interpolation, identified by ALL degree-k
simplex nodes and polynomial uniqueness. This data has no H01 or
coordinate-consistency conclusion. -/
structure CompleteNodalInterpolation {D : TopologicalSpace.Opens (E d)}
    (M : MappedMesh D) (k : ℕ) where
  interpolate : ∀ i, (E d → ℝ) →ₗ[ℝ] totalDegreeSpace d k
  nodal : ∀ i f a, (interpolate i f).val (simplexNodePoint M k i a) =
    f (simplexNodePoint M k i a)
  unique : ∀ i (p q : totalDegreeSpace d k),
    (∀ a, p.val (simplexNodePoint M k i a) = q.val (simplexNodePoint M k i a)) → p = q

theorem completeNodalInterpolation_exists {D : TopologicalSpace.Opens (E d)}
    (M : MappedMesh D) (k : ℕ) (hk : 1 ≤ k) :
    Nonempty (CompleteNodalInterpolation M k) := by
  let b (i : Fin M.n) : AffineBasis (Fin (d+1)) ℝ (E d) :=
    ⟨M.vertices i, M.independent i,
      (M.independent i).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])⟩
  have hnode (i : Fin M.n) (a : SimplexNode d k) :
      simplexNodePoint M k i a = latticeNode (b i) a := by
    unfold simplexNodePoint latticeNode
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [smul_smul]
    change ((k : ℝ)⁻¹ * ((a.val t).val : ℝ)) • M.vertices i t =
      (((a.val t).val : ℝ) / (k : ℝ)) • M.vertices i t
    rw [div_eq_mul_inv, mul_comm]
  let sample (i : Fin M.n) : (E d → ℝ) →ₗ[ℝ] (BaryIndex d k → ℝ) := {
    toFun := fun f a => f (latticeNode (b i) a)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  refine ⟨{ interpolate := fun i => (latticeLift (b i)).comp (sample i)
            nodal := ?_
            unique := ?_ }⟩
  · intro i f a
    rw [hnode]
    exact congrFun (latticeEval_lift (b i) (by omega : 0 < k) (sample i f)) a
  · intro i p q hpq
    apply latticeEval_injective (b i) (by omega : 0 < k)
    funext a
    change p.val (latticeNode (b i) a) = q.val (latticeNode (b i) a)
    rw [← hnode i a]
    exact hpq a

namespace CompleteNodalInterpolation
variable {D : TopologicalSpace.Opens (E d)} {M : MappedMesh D} {k : ℕ}
  (I : CompleteNodalInterpolation M k)

theorem reproduces (i : Fin M.n) (p : totalDegreeSpace d k) : I.interpolate i p.val = p := by
  apply I.unique i
  intro a
  exact I.nodal i p.val a

/-- X_j|T=(I_k F_T) o F_T^{-1}, in physical coordinates. This vector
field is unconstrained at the boundary and is not an H01 input. -/
def coordinateMap (i : Fin M.n) (x : E d) : E d :=
  WithLp.toLp 2 (fun a : Fin d =>
    (I.interpolate i (fun ξ => (M.T i).forward ξ a)).val ((M.T i).inverse x))

def coordinateDefectSquared (K : Set (E d)) : ℝ≥0∞ :=
  ∑ i, ∫⁻ x in K ∩ (M.T i).cell,
    ENNReal.ofReal (‖fderiv ℝ (I.coordinateMap i) x -
      ContinuousLinearMap.id ℝ (E d)‖^2)

/-- Exact identification of the original complete node set with the
recovered barycentric lattice; no smaller set of nodes is substituted. -/
theorem node_eq_lattice (i : Fin M.n) (a : SimplexNode d k) :
    simplexNodePoint M k i a =
      latticeNode (CompatibleNodal.referenceBasis M i) a := by
  unfold simplexNodePoint latticeNode
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [smul_smul]
  change ((k : ℝ)⁻¹*((a.val t).val : ℝ)) • M.vertices i t =
    (((a.val t).val : ℝ)/(k : ℝ)) • M.vertices i t
  rw [div_eq_mul_inv,mul_comm]

theorem interpolate_eq_latticeLift (hk : 0<k) (i : Fin M.n) (f : E d → ℝ) :
    I.interpolate i f = latticeLift (CompatibleNodal.referenceBasis M i)
      (fun a => f (latticeNode (CompatibleNodal.referenceBasis M i) a)) := by
  apply I.unique i
  intro a
  rw [I.nodal,node_eq_lattice i a]
  exact (congrFun (latticeEval_lift (CompatibleNodal.referenceBasis M i) hk
    (fun a => f (latticeNode (CompatibleNodal.referenceBasis M i) a))) a).symm

/-- The vector field in the original public record is exactly the
full-lattice field whose actual derivative was estimated below it. -/
theorem coordinateMap_eq_field (hk : 0<k) (i : Fin M.n) :
    I.coordinateMap i = PolynomialNodal.coordinateField M k i := by
  funext x
  rw [PolynomialNodal.coordinateField_eq]
  change WithLp.toLp 2 (fun t : Fin d =>
    (I.interpolate i (fun ξ => (M.T i).forward ξ t)).val ((M.T i).inverse x)) = _
  apply congrArg (WithLp.toLp 2)
  funext t
  rw [I.interpolate_eq_latticeLift hk i]
  rfl

theorem coordinateDefectSquared_eq_cost (hk : 0<k) (K : Set (E d)) :
    I.coordinateDefectSquared K = CellIntegral.cost M
      (fun i x => ENNReal.ofReal
        (‖fderiv ℝ (PolynomialNodal.coordinateField M k i) x-
          ContinuousLinearMap.id ℝ (E d)‖^2)) K := by
  simp only [coordinateDefectSquared,CellIntegral.cost,I.coordinateMap_eq_field hk]

end CompleteNodalInterpolation

end RitzPk.Completion.Public
