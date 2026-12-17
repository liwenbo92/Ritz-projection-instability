import RitzPk.Completion.Public.RegularFilteredWeight

/-! Bounds on the two derivatives needed for the last weighted residual.
The projection used to read the trace is allowed to have singular linear
part. All polynomial comparisons use the same full-dimensional child. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal
open PolynomialHistory.NodalImage
open scoped Classical NNReal

variable {d q n : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem polynomial_gap (M : MappedMesh Ω) (i : Fin M.n)
    {p v : E d → E d} (hp : VectorPolynomial n p) (hv : VectorPolynomial n v)
    (hn : 0 < n) {F : ℕ → ℝ} (hF : ∀ j, 0 < F j) (hnodes : NodeRates d n F)
    {H L a : ℝ} (hH : 0 < H) (hL : 0 < L) (ha : 0 < a)
    (he : AffineControl (toRaw M i) H L)
    (h : ∀ y ∈ (M.T i).refCell, dist (p y) (v y) ≤ a)
    {j : ℕ} (hj : 0 < j) {x : E d} (hx : x ∈ (M.T i).refCell) :
    JetEstimate.gap j p v x ≤ a * (F j * (L/H)^j) := by
  obtain ⟨f,hf,hb,hr⟩ := normalize_difference M i hn hp hv ha (by
    intro b
    exact h _ ((referenceBasis_hull M i).subset (latticeNode_mem _ hn b)))
  let g := f ∘ (toRaw M i).symm
  have hg : ContDiff ℝ ⊤ g := (vector_poly_pullback hf (toRaw M i).symm).smooth
  have hh : ‖iteratedFDeriv ℝ j g x‖ ≤ F j*(L/H)^j :=
    (ChildAffine.iteratedFDeriv_comp_affine_norm f (toRaw M i).symm j x).trans
      (mul_le_mul (hnodes f hf hb j _ (toRaw_into M i hx))
        (pow_le_pow_left₀ (norm_nonneg _) (control_symm he hH hL) j)
        (by positivity) (hF _).le)
  have heq : (fun y => p y - v y) = fun y => (0 : E d → E d) y + a • g y := by
    funext y
    rw [congrFun hr y,add_sub_cancel_left,Pi.zero_apply,zero_add]
  have hz : iteratedFDeriv ℝ j (0 : E d → E d) x = 0 := by
    cases j with
    | zero => omega
    | succ r => exact VectorPolynomial.next_zero (r := r) (p := 0) (zero_degree r) x
  have hpr : ContDiffAt ℝ j p x := (hp.smooth.of_le le_top).contDiffAt
  have hvr : ContDiffAt ℝ j v x := (hv.smooth.of_le le_top).contDiffAt
  rw [← jet_sub hpr hvr,heq]
  apply (add_smul_jet 0 g contDiff_const hg a ha.le j x).trans
  rw [hz,norm_zero,zero_add]
  exact mul_le_mul_of_nonneg_left hh ha.le

set_option maxHeartbeats 1800000 in
/-- The input u is the regular representative of the error after
collapse to one marked anchor. No derivative of e is requested. -/
theorem anchor_estimate (d n : ℕ) (hq : 0 < q) (hn : q ≤ n)
    {L A K : ℝ} (hL : 0 < L) (hA : 0 < A) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)
      (U : Set (E d)) (i : Fin M.n) (e : Fin M.n → E d → E d) (a : Fin (d+1)),
      a ∈ marked M U i → ∀ u : E d → E d,
      (∀ y ∈ (M.T i).refCell, u y = e i (project M U i a y)) →
      (∀ y ∈ (M.T i).refCell, ContDiffAt ℝ (↑(q+1:ℕ)) u y) →
      (∀ y ∈ (M.T i).refCell, ‖iteratedFDeriv ℝ (q+1) u y‖ ≤ A) →
      0 < diam (M.T i).refCell → AffineControl (toRaw M i) (diam (M.T i).refCell) L →
      ∀ c : E d →ᵃ[ℝ] ℝ, ‖c.linear.toContinuousLinearMap‖ * diam (M.T i).refCell ≤ K →
      ∀ x ∈ (M.T i).refCell, ‖c x‖ ≤ 1 →
        ‖iteratedFDeriv ℝ (q+1) (fun z =>
          c z • (u z - partialLift M U e n i (project M U i a z))) x‖ ≤ B := by
  have hn' := hq.trans_le hn
  obtain ⟨F,hF,hnode⟩ := canonical_node_rates (d := d) hn'
  obtain ⟨C,hC,hdis⟩ := partial_distance d n
  let b := (2+C)*A
  let cost (j : ℕ) := b*F j*L^j
  have hb : 0 < b := by unfold b; positivity
  have hcost (j : ℕ) : 0 < cost j := mul_pos (mul_pos hb (hF _)) (pow_pos hL _)
  have hlo := add_pos hA (hcost q)
  have hhi := add_pos hA (hcost (q+1))
  refine ⟨A+cost (q+1)+((q+1:ℕ):ℝ)*K*(A+cost q),
    add_pos_of_pos_of_nonneg hhi (mul_nonneg (mul_nonneg (by positivity) hK) hlo.le),?_⟩
  intro Ω M U i e a ha u he hu ht hH hM c hc x hx hc'
  let S := (M.T i).refCell
  let H := diam S
  let π := project M U i a
  let v := fun z => partialLift M U e n i (π z)
  have hv : VectorPolynomial n v := fun t =>
    totalDegree_comp_affine (degree_partial M U e n i t) π
  have hs : Convex ℝ S := by
    unfold S
    rw [M.refSimplex]
    exact convex_convexHull ℝ _
  obtain ⟨p,hp,hval,hgap⟩ := trace_model hs (M.T i).boundedRef
    ⟨_,reference_vertex_mem M i 0⟩ hA.le hu ht
  have hpn : VectorPolynomial n p := fun t => totalDegreeSpace_mono hn (hp t)
  have htrace (y : E d) (hy : y ∈ M.referenceFace i (marked M U i)) :
      dist (e i y) (p y) ≤ A * H^(q+1) := by
    have h := referenceFace_subset M i _ hy
    have he' : u y = e i y := by
      rw [he y h,project_fixed M U i a hy,AffineMap.id_apply]
    exact he' ▸ hval y h
  let w : Fin M.n → E d → E d := fun _ => p
  have hd := hdis M U i e w (mul_pos hA (pow_pos hH (q+1))) htrace
  have hfull (y : E d) (hy : y ∈ S) : dist (p y) (v y) ≤ b * H^(q+1) := by
    have hm : π y ∈ M.referenceFace i (marked M U i) := into_marked M U i ha hy
    have hr := hd (π y) (referenceFace_subset M i _ hm)
    have hwp : partialLift M U w n i (π y) = p (π y) :=
      exact_at_degree M U w hn' i p hpn (fun _ _ => rfl) hm
    rw [hwp] at hr
    have h1 : dist (p y) (e i (π y)) ≤ A*H^(q+1) := by
      rw [dist_comm,← show u y = e i (π y) from he y hy]
      exact hval y hy
    apply (dist_triangle (p y) (e i (π y)) (v y)).trans
    apply (add_le_add h1 ((dist_triangle (e i (π y)) (p (π y)) (v y)).trans
      (add_le_add (htrace _ hm) (dist_comm _ _ |>.trans_le hr)))).trans_eq
    unfold b H S
    ring
  have hpoly (j : ℕ) (hj : 0 < j) :
      JetEstimate.gap j p v x ≤ b * H^(q+1) * (F j * (L/H)^j) :=
    polynomial_gap M i hpn hv hn' hF hnode hH hL
      (mul_pos hb (pow_pos hH _)) hM hfull hj hx
  have hr : ContDiffAt ℝ (↑(q+1:ℕ)) v x := (hv.smooth.of_le le_top).contDiffAt
  have hreg := (hu x hx).sub hr
  apply weight_bound (f := fun z => u z - v z) c hreg hlo.le hc' hc
  · rw [jet_sub (hu x hx) hr,JetEstimate.gap]
    have h1 := hpoly (q+1) (Nat.succ_pos _)
    rw [JetEstimate.gap,hp.next_zero x,zero_sub,norm_neg] at h1
    refine (norm_sub_le _ _).trans (add_le_add (ht x hx) (h1.trans_eq ?_))
    unfold cost
    have hpos : 0 < H := hH
    rw [div_pow]
    field_simp [hpos.ne'] <;> ring
  · have huq : ContDiffAt ℝ q u x := (hu x hx).of_le (by exact_mod_cast Nat.le_succ q)
    have hvq : ContDiffAt ℝ q v x := (hv.smooth.of_le le_top).contDiffAt
    rw [jet_sub huq hvq,JetEstimate.gap,← dist_eq_norm]
    apply (dist_triangle _ (iteratedFDeriv ℝ q p x) _).trans
    rw [dist_comm (iteratedFDeriv ℝ q u x),dist_eq_norm,dist_eq_norm]
    apply (add_le_add (hgap x hx) (hpoly q hq)).trans_eq
    change A*H + b*H^(q+1)*(F q*(L/H)^q) = (A+cost q)*H
    unfold cost
    have hpos : 0 < H := hH
    rw [div_pow,pow_succ]
    field_simp [hpos.ne'] <;> ring

end RitzPk.Completion.Public.FilteredLift
