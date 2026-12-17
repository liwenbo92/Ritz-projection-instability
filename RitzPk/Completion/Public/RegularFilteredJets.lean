import RitzPk.Completion.Public.RegularFilteredSecants

/-!
# High derivatives of the polynomial part of the filtered correction

Approximate only on the marked face. The partial lifts of a trace and
of its approximant stay uniformly close on the entire raw simplex.
The latter lift stabilizes at the approximant's degree. This removes
all its coefficients from the estimate one order higher.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal Set Metric
open PolynomialHistory.NodalImage
open scoped Classical BigOperators NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem normalize_difference (M : MappedMesh Ω) (i : Fin M.n) (hq : 0 < q)
    {p v : E d → E d} (hp : VectorPolynomial q p) (hv : VectorPolynomial q v)
    {a : ℝ} (ha : 0 < a)
    (h : ∀ b : BaryIndex d q, dist (p (latticeNode (referenceBasis M i) b))
      (v (latticeNode (referenceBasis M i) b)) ≤ a) :
    ∃ f : E d → E d, VectorPolynomial q f ∧
      (∀ b : BaryIndex d q, ‖f (latticeNode (FixedGrid.canonicalBasis d) b)‖ ≤ 1) ∧
      p = fun z => v z + a • (f ∘ (toRaw M i).symm) z := by
  let A := toRaw M i
  let f (x : E d) := a⁻¹ • (p (A x) - v (A x))
  refine ⟨f,?_,?_,?_⟩
  · intro t
    exact (totalDegreeSpace d q).smul_mem a⁻¹
      (totalDegree_comp_affine ((totalDegreeSpace d q).sub_mem (hp t) (hv t)) A.toAffineMap)
  · intro b
    have hb : A (latticeNode (FixedGrid.canonicalBasis d) b) =
        latticeNode (referenceBasis M i) b :=
      CoordinateNecessity.basisEquiv_latticeNode _ _ hq b
    dsimp only [f]
    rw [hb,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
      ← dist_eq_norm,← div_eq_inv_mul,div_le_one ha]
    exact h b
  · funext x
    change p x = v x + a • (a⁻¹ • (p (A (A.symm x)) - v (A (A.symm x))))
    rw [A.apply_symm_apply,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    abel

theorem sample_distance (d : ℕ) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : TopologicalSpace.Opens (E d)}
      (M : MappedMesh Ω) (i : Fin M.n) (e u : Fin M.n → E d → E d)
      {a : ℝ}, 0 < a → (∀ x ∈ (M.T i).refCell, dist (e i x) (u i x) ≤ a) →
      ∀ x ∈ (M.T i).refCell, dist (sample M e q i x) (sample M u q i x) ≤ C * a := by
  obtain ⟨C,hC,hnode⟩ := canonical_node_rates (d := d) hq
  refine ⟨C 0,hC 0,?_⟩
  intro Ω M i e u a ha h x hx
  have hp : VectorPolynomial q (sample M e q i) := sample_degree M e q i
  have hv : VectorPolynomial q (sample M u q i) := sample_degree M u q i
  obtain ⟨f,hf,hn,he⟩ := normalize_difference M i hq hp hv ha (by
    intro b
    rw [sample_node M e hq i b,sample_node M u hq i b]
    exact h _ ((referenceBasis_hull M i).subset (latticeNode_mem _ hq b)))
  have hb : ‖f ((toRaw M i).symm x)‖ ≤ C 0 := by
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,
      LinearIsometryEquiv.norm_map] using hnode f hf hn 0 _ (toRaw_into M i hx)
  rw [congrFun he x,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ha,
    mul_comm (C 0)]
  exact mul_le_mul_of_nonneg_left hb ha.le

theorem correction_distance (M : MappedMesh Ω) (U : Set (E d)) (i : Fin M.n)
    (e u : Fin M.n → E d → E d) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ M.referenceFace i (marked M U i), dist (e i x) (u i x) ≤ a)
    (x : E d) (hx : x ∈ (M.T i).refCell) :
    dist (correction M U e i x) (correction M U u i x) ≤ a := by
  have hu (j : Fin (d+1)) : ‖datum M U e i x j - datum M U u i x j‖ ≤ a := by
    rw [← dist_eq_norm]
    by_cases hj : j ∈ marked M U i
    · simp only [datum,if_pos hj]
      exact h _ (into_marked M U i hj hx)
    · simpa only [datum,if_neg hj,dist_self] using ha
  rw [correction,correction,dist_eq_norm,nodal_apply,nodal_apply,← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  exact nodal_norm_le (referenceBasis M i)
    (fun j => datum M U e i x j - datum M U u i x j) ((referenceBasis_hull M i).symm.subset hx) hu

/-- One bound independent of the raw simplex and of the marked subset.
There is no assertion of a common bound for all n. -/
theorem partial_distance (d n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)
      (U : Set (E d)) (i : Fin M.n) (e u : Fin M.n → E d → E d) {a : ℝ}, 0 < a →
      (∀ x ∈ M.referenceFace i (marked M U i), dist (e i x) (u i x) ≤ a) →
      ∀ x ∈ (M.T i).refCell, dist (partialLift M U e n i x) (partialLift M U u n i x) ≤ C*a := by
  induction n with
  | zero =>
    refine ⟨1,zero_lt_one,?_⟩
    intro Ω M U i e u a ha _ x hx
    simpa only [partialLift,Pi.zero_apply,dist_self,one_mul] using ha.le
  | succ n ih =>
    obtain ⟨C,hC,hp⟩ := ih
    obtain ⟨B,hB,hb⟩ := sample_distance d (Nat.succ_pos n)
    refine ⟨C+B*(1+C),by positivity,?_⟩
    intro Ω M U i e u a ha h x hx
    let r := e - partialLift M U e n
    let s := u - partialLift M U u n
    have hprev := hp M U i e u ha h
    have hr (y : E d) (hy : y ∈ M.referenceFace i (marked M U i)) :
        dist (r i y) (s i y) ≤ a+C*a :=
      calc
        _ ≤ dist (e i y) (u i y) +
            dist (partialLift M U e n i y) (partialLift M U u n i y) := dist_sub_sub_le _ _ _ _
        _ ≤ _ := add_le_add (h y hy) (hprev y (referenceFace_subset M i _ hy))
    have ha' : 0 < a+C*a := by positivity
    have hv := hb M i _ _ ha' (correction_distance M U i r s ha'.le hr) x hx
    rw [partialLift,partialLift]
    simp only [Pi.add_apply]
    calc
      _ ≤ dist (partialLift M U e n i x) (partialLift M U u n i x) +
          dist (sample M (correction M U r) (n+1) i x)
            (sample M (correction M U s) (n+1) i x) := dist_add_add_le _ _ _ _
      _ ≤ _ := (add_le_add (hprev x hx) hv).trans_eq (by ring)

/-- Apply canonical polynomial estimates to a difference of two lifts.
No differentiability at all is required of the original trace e. -/
theorem partial_jet (d n : ℕ) (hq : 0 < q) (hn : q ≤ n)
    {L : ℝ} (hL : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)
      (U : Set (E d)) (i : Fin M.n) (e : Fin M.n → E d → E d) (p : E d → E d)
      {H a : ℝ}, 0 < H → AffineControl (toRaw M i) H L → 0 < a →
      VectorPolynomial q p →
      (∀ x ∈ M.referenceFace i (marked M U i), dist (e i x) (p x) ≤ a) →
      ∀ x ∈ (M.T i).refCell,
        ‖iteratedFDeriv ℝ (q+1) (partialLift M U e n i) x‖ ≤ B*a/H^(q+1) := by
  have hn' := hq.trans_le hn
  obtain ⟨C,hC,hp⟩ := partial_distance d n
  obtain ⟨F,hF,hnode⟩ := canonical_node_rates (d := d) hn'
  refine ⟨C*F (q+1)*L^(q+1),mul_pos (mul_pos hC (hF _)) (pow_pos hL _),?_⟩
  intro Ω M U i e p H a hH hA ha hv he x hx
  let u : Fin M.n → E d → E d := fun _ => p
  let v := partialLift M U u n i
  have hvq : VectorPolynomial q v := by
    dsimp only [v]
    rw [stable M U u hq i p hv (fun _ _ => rfl) n hn]
    exact degree_partial M U u q i
  have hvn : VectorPolynomial n v := degree_partial M U u n i
  have hw : VectorPolynomial n (partialLift M U e n i) := degree_partial M U e n i
  obtain ⟨f,hf,hb,hr⟩ := normalize_difference M i hn' hw hvn (mul_pos hC ha) (by
    intro b
    exact hp M U i e u ha he _ ((referenceBasis_hull M i).subset (latticeNode_mem _ hn' b)))
  let g := f ∘ (toRaw M i).symm
  have hg : ContDiff ℝ ⊤ g := (vector_poly_pullback hf (toRaw M i).symm).smooth
  have hjet : ‖iteratedFDeriv ℝ (q+1) g x‖ ≤ F (q+1)*(L/H)^(q+1) :=
    (ChildAffine.iteratedFDeriv_comp_affine_norm f (toRaw M i).symm (q+1) x).trans
      (mul_le_mul (hnode f hf hb (q+1) _ (toRaw_into M i hx))
        (pow_le_pow_left₀ (norm_nonneg _) (control_symm hA hH hL) _)
        (by positivity) (hF _).le)
  rw [hr]
  apply (add_smul_jet v g hvq.smooth hg (C*a) (mul_pos hC ha).le (q+1) x).trans
  rw [hvq.next_zero x,norm_zero,zero_add]
  apply (mul_le_mul_of_nonneg_left hjet (mul_pos hC ha).le).trans_eq
  rw [div_pow]
  ring

/-- A Taylor approximation to order q on the marked set suffices for a
uniform raw derivative of order q+1 for every fixed final degree n ≥ q. -/
theorem partial_uniform (d n : ℕ) (hq : 0 < q) (hn : q ≤ n)
    {L A : ℝ} (hL : 0 < L) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)
      (U : Set (E d)) (i : Fin M.n) (e : Fin M.n → E d → E d) (p : E d → E d)
      {H : ℝ}, 0 < H → AffineControl (toRaw M i) H L → VectorPolynomial q p →
      (∀ x ∈ M.referenceFace i (marked M U i), dist (e i x) (p x) ≤ A * H^(q+1)) →
      ∀ x ∈ (M.T i).refCell, ‖iteratedFDeriv ℝ (q+1) (partialLift M U e n i) x‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := partial_jet d n hq hn hL
  refine ⟨B*A,mul_pos hB hA,?_⟩
  intro Ω M U i e p H hH hM hp he x hx
  apply (h M U i e p hH hM (mul_pos hA (pow_pos hH _)) hp he x hx).trans_eq
  rw [← mul_assoc,mul_div_cancel_right₀ _ (pow_pos hH _).ne']

end RitzPk.Completion.Public.FilteredLift
