import RitzPk.Completion.Core.InverseNeighborCutoff
import RitzMain.Realization.WeakPairMollification

/-!
# A physical tube around the whole central cell

The true H01 graph of the actual compatible star cutoff has a global
essential gradient bound.  The protected weak-gradient theorem is
applied on the convex open set UNIV in the physical ambient space.
Continuity identifies its Lipschitz representative with the original
cellwise field everywhere.  Its value one on the central cell and zero
outside the entire star then force a full closed physical ball around
EVERY point of the central cell to lie in that star.

No claim that an inverse map is Lipschitz from its AE derivative on a
nonconvex physical cell is used.  No ball, tube, patch Poincare, or nodal
estimate is a new assumption of the final theorem.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory Filter
open Public CompatibleNodal
open scoped Classical NNReal ENNReal Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The finite mesh-dependent Lipschitz constant used to construct the
H01 field is discarded here.  The protected convex-ambient argument
gives the stated constant from the actual essential gradient bound. -/
theorem cutoff_lipschitz (R : FixedRealization Ω) (t : Fin R.mesh.n)
    (hinside : star R.mesh t ⊆ (Ω : Set (E d)))
    {r L Q : ℝ} (hr : 0 < r) (hL : 0 < L) (hQ : 1 ≤ Q)
    (ht : 0 < diam (R.mesh.T t).cell)
    (href : ∀ i, VertexNeighbors R.mesh t i → r ≤ physicalInradius (R.mesh.T i).refCell)
    (hneighbor : ∀ i, VertexNeighbors R.mesh t i →
      diam (R.mesh.T t).cell/Q ≤ diam (R.mesh.T i).cell)
    (hinverse : ∀ i, VertexNeighbors R.mesh t i →
      ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
        diam (R.mesh.T i).cell * ‖fderiv ℝ (R.mesh.T i).inverse x‖ ≤ L) :
    LipschitzWith (Real.toNNReal (cutoffConstant d r L Q / diam (R.mesh.T t).cell))
      (cutoff R t) := by
  obtain ⟨u,hu,hDu⟩ := exists_fullMappedPk_cutoff R t hinside 1 le_rfl
  have hC : 0 ≤ cutoffConstant d r L Q / diam (R.mesh.T t).cell :=
    div_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (cutoffConstant_ge_one hr hL hQ)) ht.le
  let C : ℝ≥0 := Real.toNNReal (cutoffConstant d r L Q / diam (R.mesh.T t).cell)
  have hgrad := ae_cutoff_gradient_bound R t hr hL hQ ht href hneighbor hinverse
  have hgraph : ∀ᵐ x ∂volume.restrict (univ : Set (E d)),
      ‖((show H01 Ω from u.val) : GraphL2 d).2 x‖ ≤ (C : ℝ) := by
    simp only [Measure.restrict_univ]
    filter_upwards [hDu,hgrad] with x hx hbound
    change ‖H01_gradient Ω (show H01 Ω from u.val) x‖ ≤ (C : ℝ)
    rw [hx]
    simpa only [C,Real.coe_toNNReal _ hC] using hbound
  obtain ⟨g,hg,hvalue⟩ := WeakPairMollification.exists_lipschitzRepresentative_on_convexOpen
    ((show H01 Ω from u.val) : GraphL2 d) (H01_hasWeakGradientL2 Ω (show H01 Ω from u.val).property)
    univ isOpen_univ convex_univ hgraph
  have hvalue' : (H01_value Ω (show H01 Ω from u.val) : E d → ℝ) =ᵐ[volume] g := by
    simpa only [Measure.restrict_univ,H01_value_apply] using hvalue
  have he : cutoff R t = g := Measure.eq_of_ae_eq (hu.symm.trans hvalue')
    (cutoff_continuous R t hinside) hg.continuous
  rw [he]
  exact hg

/-- Elementary final step, specialized to the ACTUAL constructed
cutoff.  Its Lipschitz estimate is derived above and in the consumer,
rather than supplied as a new family hypothesis. -/
theorem closedBall_subset_star_of_cutoff_lipschitz
    (R : FixedRealization Ω) (t : Fin R.mesh.n)
    {C : ℝ} (hC : 0 < C) (ht : 0 < diam (R.mesh.T t).cell)
    (hLip : LipschitzWith (Real.toNNReal (C / diam (R.mesh.T t).cell)) (cutoff R t))
    {z : E d} (hz : z ∈ (R.mesh.T t).cell) :
    closedBall z (diam (R.mesh.T t).cell / (2*C)) ⊆ star R.mesh t := by
  intro x hx
  by_contra hxstar
  have hx0 : cutoff R t x = 0 := cutoff_zero_outside R t hxstar
  have hz1 : cutoff R t z = 1 := cutoff_on_central R t hz
  have hdist : 1 ≤ (C / diam (R.mesh.T t).cell) * dist x z := by
    have h := hLip.dist_le_mul x z
    rw [hx0,hz1,Real.coe_toNNReal _ (div_nonneg hC.le ht.le)] at h
    simpa only [Real.dist_eq,zero_sub,abs_neg,abs_one] using h
  have hsmall : (C / diam (R.mesh.T t).cell) * dist x z ≤ (1 : ℝ)/2 := by
    calc
      _ ≤ (C / diam (R.mesh.T t).cell) * (diam (R.mesh.T t).cell / (2*C)) :=
        mul_le_mul_of_nonneg_left hx (div_nonneg hC.le ht.le)
      _ = (1 : ℝ)/2 := by field_simp [hC.ne',ht.ne'] <;> ring
  linarith

/-- Genuine physical tube, obtained from only the original star-local
reference, inverse, and neighbor-size assumptions.  Every degree-k
node is included because the statement covers every point of the cell. -/
theorem whole_cell_tube (R : FixedRealization Ω) (t : Fin R.mesh.n)
    (hinside : star R.mesh t ⊆ (Ω : Set (E d)))
    {r L Q : ℝ} (hr : 0 < r) (hL : 0 < L) (hQ : 1 ≤ Q)
    (ht : 0 < diam (R.mesh.T t).cell)
    (href : ∀ i, VertexNeighbors R.mesh t i → r ≤ physicalInradius (R.mesh.T i).refCell)
    (hneighbor : ∀ i, VertexNeighbors R.mesh t i →
      diam (R.mesh.T t).cell/Q ≤ diam (R.mesh.T i).cell)
    (hinverse : ∀ i, VertexNeighbors R.mesh t i →
      ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
        diam (R.mesh.T i).cell * ‖fderiv ℝ (R.mesh.T i).inverse x‖ ≤ L)
    {z : E d} (hz : z ∈ (R.mesh.T t).cell) :
    closedBall z (diam (R.mesh.T t).cell / (2*cutoffConstant d r L Q)) ⊆ star R.mesh t := by
  have hC : 0 < cutoffConstant d r L Q :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (cutoffConstant_ge_one hr hL hQ)
  exact closedBall_subset_star_of_cutoff_lipschitz R t hC ht
    (cutoff_lipschitz R t hinside hr hL hQ ht href hneighbor hinverse) hz

end RitzPk.Completion.InverseNeighbor
