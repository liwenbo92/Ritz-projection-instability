import RitzPk.Completion.Public.RegularFilteredLift
import RitzPk.Completion.Geometry.BoundaryProjectionEstimates
import RitzPk.Completion.Core.CoordinateNecessityNormalization
import RitzPk.Completion.Public.PolynomialInverseRates
import RitzPk.Completion.Public.PolynomialTaylor

/-!
# A shape-uniform secant bound for a finite number of lift corrections

The normalized interpolation estimate is used only on a polynomial
whose data have been divided by the product of the incoming Lipschitz
bound and the diameter of this child. The same diameter cancels before
we accumulate the cost over the successive degrees.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal Set Metric
open PolynomialHistory.NodalImage
open scoped Classical BigOperators NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ : ℝ}

/-- Secants on individual reference cells with one common budget. -/
def Secants (M : MappedMesh Ω) (e : Fin M.n → E d → E d) (L : ℝ) : Prop :=
  ∀ i, ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
    dist (e i x) (e i y) ≤ L * dist x y

theorem sample_node (M : MappedMesh Ω) (e : Fin M.n → E d → E d)
    (hq : 0 < q) (i : Fin M.n) (a : BaryIndex d q) :
    sample M e q i (latticeNode (referenceBasis M i) a) = e i (latticeNode (referenceBasis M i) a) := by
  ext t
  exact congrFun (latticeEval_lift (referenceBasis M i) hq
    (fun b => e i (latticeNode (referenceBasis M i) b) t)) a

theorem correction_value (M : MappedMesh Ω) (U : Set (E d)) (e : Fin M.n → E d → E d)
    {L : ℝ} (hL : 0 ≤ L) (hz : ∀ i j, e i (M.vertices i j) = 0)
    (he : Secants M e L) (i : Fin M.n) {x : E d} (hx : x ∈ (M.T i).refCell) :
    ‖correction M U e i x‖ ≤ L * diam (M.T i).refCell := by
  apply nodal_norm_le (referenceBasis M i) (datum M U e i x)
    ((referenceBasis_hull M i).symm.subset hx)
  intro a
  by_cases ha : a ∈ marked M U i
  · have hp := referenceFace_subset M i _ (into_marked M U i ha hx)
    have hv := reference_vertex_mem M i a
    have ht := he i _ hp _ hv
    rw [hz i a,dist_zero_right] at ht
    rw [datum,if_pos ha]
    exact ht.trans (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem (M.T i).boundedRef hp hv) hL)
  · rw [datum,if_neg ha,norm_zero]
    exact mul_nonneg hL diam_nonneg

theorem sample_secants (hd : 0 < d) (hk : 0 < κ) (hq : 0 < q) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)
      (e : Fin M.n → E d → E d) {L : ℝ}, RefShape M κ → 0 < L →
      (∀ i, ∀ x ∈ (M.T i).refCell, ‖e i x‖ ≤ L * diam (M.T i).refCell) →
      Secants M (sample M e q) (A*L) := by
  obtain ⟨C,hC,hr⟩ := canonical_node_rates (d := d) hq
  obtain ⟨B,hB,hb⟩ := AffineSimplexNormalization.exists_uniform_normalization
    hd (FixedGrid.canonicalBasis d) κ hk
  refine ⟨C 1 * B,mul_pos (hC 1) hB,?_⟩
  intro Ω M e L hs hL he i x hx y hy
  let b := referenceBasis M i
  have hcell : affineBasisHull b = (M.T i).refCell := referenceBasis_hull M i
  have hp : 0 < physicalInradius (affineBasisHull b) := by rw [hcell]; exact (hs i).1
  have hs' : diam (affineBasisHull b) / physicalInradius (affineBasisHull b) ≤ κ := by
    rw [hcell]
    exact (hs i).2
  have hh := (AffineSimplexNormalization.physical_ball_of_shape hd b hk hp hs').1
  have hmap := hb b hp hs'
  rw [hcell] at hh hmap
  let H := diam (M.T i).refCell
  let A := toRaw M i
  let f := fun u => (L*H)⁻¹ • sample M e q i (A u)
  have hf : VectorPolynomial q f := by
    intro t
    exact (totalDegreeSpace d q).smul_mem (L*H)⁻¹
      (totalDegree_comp_affine (sample_degree M e q i t) A.toAffineMap)
  have hscale : 0 < L*H := mul_pos hL hh
  have hn (a : BaryIndex d q) : ‖f (latticeNode (FixedGrid.canonicalBasis d) a)‖ ≤ 1 := by
    have ha : A (latticeNode (FixedGrid.canonicalBasis d) a) = latticeNode b a :=
      CoordinateNecessity.basisEquiv_latticeNode _ _ hq a
    dsimp only [f]
    rw [ha,show sample M e q i (latticeNode b a) = _ from sample_node M e hq i a,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hscale),← div_eq_inv_mul,div_le_one hscale]
    exact he i _ (hcell.subset (latticeNode_mem b hq a))
  have hw : dist (f (A.symm x)) (f (A.symm y)) ≤ C 1 * (B/H * dist x y) :=
    (C1.canonical_secant hr hf hn (toRaw_into M i hx) (toRaw_into M i hy)).trans
      (mul_le_mul_of_nonneg_left (C1.inverse_dist hh hB (e := A) hmap x y) (hC 1).le)
  have hv (z : E d) : sample M e q i z = (L*H) • f (A.symm z) := by
    dsimp only [f]
    rw [A.apply_symm_apply,smul_smul,mul_inv_cancel₀ hscale.ne',one_smul]
  rw [hv x,hv y,dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hscale,
    ← dist_eq_norm]
  apply (mul_le_mul_of_nonneg_left hw hscale.le).trans_eq
  have hH : 0 < H := hh
  field_simp [hH.ne'] <;> ring

/-- The partial interpolation inherits vertex vanishing. Thus each new
correction again has data bounded by the local diameter times its budget. -/
theorem residual_secants (hd : 0 < d) (hk : 0 < κ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)
      (U : Set (E d)) (e : Fin M.n → E d → E d) {L : ℝ}, RefShape M κ → 0 < L →
      (∀ i j, e i (M.vertices i j) = 0) → Secants M e L →
      Secants M (e - partialLift M U e n) (B*L) := by
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro Ω M U e L _ _ _ he
    simpa only [partialLift,sub_zero,one_mul] using he
  | succ n ih =>
    obtain ⟨B,hB,h⟩ := ih
    obtain ⟨A,hA,hI⟩ := sample_secants hd hk (Nat.succ_pos n)
    refine ⟨(1+A)*B,by positivity,?_⟩
    intro Ω M U e L hs hL hz he
    let r := e - partialLift M U e n
    have hr : Secants M r (B*L) := h M U e hs hL hz he
    have hv (i : Fin M.n) (j : Fin (d+1)) : r i (M.vertices i j) = 0 := by
      change e i (M.vertices i j) - partialLift M U e n i (M.vertices i j) = 0
      rw [partial_vertex M U e n i j (hz i j),sub_zero,hz]
    have hbl := mul_pos hB hL
    have hw := hI M (correction M U r) hs hbl
      (fun i _ hx => correction_value M U r hbl.le hv hr i hx)
    rw [partialLift,sub_add_eq_sub_sub]
    intro i x hx y hy
    let v := sample M (correction M U r) (n+1)
    change dist (r i x - v i x) (r i y - v i y) ≤ _
    exact (dist_sub_sub_le _ _ _ _).trans
      ((add_le_add (hr i x hx y hy) (hw i x hx y hy)).trans_eq (by ring))

theorem clear_secants (hd : 0 < d) (hk : 0 < κ) (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)
      (U : Set (E d)) (e : Fin M.n → E d → E d) {L : ℝ}, RefShape M κ → 0 < L →
      (∀ i j, e i (M.vertices i j) = 0) →
      (∀ i, ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
        dist (e i x) (e i y) ≤ L * dist x y) →
      ∀ i, ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
        dist (clearFace M U e n i x) (clearFace M U e n i y) ≤ B * L * dist x y := by
  obtain ⟨B,hB,h⟩ := residual_secants hd hk n
  let K := ((d+1:ℕ):ℝ)*κ
  have hK : 0 < K := by unfold K; positivity
  refine ⟨(1+2*K)*B,by positivity,?_⟩
  intro Ω M U e L hs hL hz he i x hx y hy
  let r := e - partialLift M U e n
  have hr : Secants M r (B*L) := h M U e hs hL hz he
  have hv (i : Fin M.n) (j : Fin (d+1)) : r i (M.vertices i j) = 0 := by
    change e i (M.vertices i j) - partialLift M U e n i (M.vertices i j) = 0
    rw [partial_vertex M U e n i j (hz i j),sub_zero,hz]
  have hw : (∑ a, ‖coordDerivative (referenceBasis M i) a‖) * diam (M.T i).refCell ≤ K := by
    have hir := (hs i).1
    have hshape := (hs i).2
    rw [← referenceBasis_hull M i] at hir hshape ⊢
    simpa only [Fintype.card_fin,K] using
      sum_coordDerivative_mul_diam_le_of_shape (referenceBasis M i) hir hshape
  unfold clearFace lift
  rw [sub_add_eq_sub_sub,mul_assoc (1+2*K) B L]
  exact shift_dist M U r hv i hw (mul_pos hB hL).le (hr i) hx hy

end RitzPk.Completion.Public.FilteredLift
