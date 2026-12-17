import RitzPk.Completion.Public.PolynomialInverseRates
import RitzPk.Completion.Public.PolynomialTaylorJets

/-!
# Interpolating one order above the available Taylor model

The error at a node has size A H^(r+1) in the parent coordinates.
When interpolation uses degree r+1, the highest derivative costs the
entire power of H. Its model term vanishes, since the rth derivative of
the model polynomial is globally constant. No extra derivative of the
chart is assumed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FixedChart Set Metric Filter
open scoped Classical Topology NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {A L H : ℝ} {C : ℕ → ℝ}

theorem vector_poly_pullback {f : E d → E d} (hf : VectorPolynomial q f)
    (e : E d ≃ᵃ[ℝ] E d) : VectorPolynomial q (f ∘ e) :=
  fun l => totalDegree_comp_affine (hf l) e.toAffineMap

theorem scale_cancel (hH : 0 < H) (hu : H ≤ 1) (hA : 0 < A) (hL : 0 < L)
    (hC : ∀ j, 0 < C j) {j : ℕ} (hj : j ≤ q+1) :
    A*H^(q+1)*(C j*(L/H)^j) ≤ A*C j*L^j := by
  have hl : H^(q+1) ≤ H^j := pow_le_pow_of_le_one hH.le hu hj
  calc
    _ ≤ A*H^j*(C j*(L/H)^j) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl hA.le) (mul_nonneg (hC j).le (by positivity))
    _ = _ := by rw [div_pow]; field_simp [hH.ne']

/-- Use right currying to pass a constant jet down to a constant
function. At every order the currying maps preserve the norm of a
difference. -/
theorem JetEstimate.next_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {r : ℕ} (p : E d → V)
    (hc : ∀ y z, iteratedFDeriv ℝ r p y = iteratedFDeriv ℝ r p z) (x : E d) :
    iteratedFDeriv ℝ (r+1) p x = 0 := by
  induction r generalizing V with
  | zero =>
    have he : p = fun _ => p x := by
      funext y
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have h : ‖iteratedFDeriv ℝ 0 p y - iteratedFDeriv ℝ 0 p x‖ = 0 := by
        rw [hc y x,sub_self,norm_zero]
      simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,
        ← map_sub,LinearIsometryEquiv.norm_map] using h
    have hd : fderiv ℝ p x = 0 := by
      rw [he]
      simp
    apply norm_eq_zero.mp
    change ‖iteratedFDeriv ℝ 1 p x‖ = 0
    rw [norm_iteratedFDeriv_one,hd,norm_zero]
  | succ r ih =>
    have hd (y z : E d) : iteratedFDeriv ℝ r (fderiv ℝ p) y =
        iteratedFDeriv ℝ r (fderiv ℝ p) z := by
      have h := hc y z
      simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply] at h
      exact (continuousMultilinearCurryRightEquiv' ℝ r (E d) V).symm.injective h
    have hz := ih (fderiv ℝ p) hd
    apply norm_eq_zero.mp
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map]
    exact norm_eq_zero.mpr hz

theorem VectorPolynomial.next_zero {r : ℕ} {p : E d → E d}
    (hp : VectorPolynomial r p) (x : E d) :
    iteratedFDeriv ℝ (r+1) p x = 0 :=
  JetEstimate.next_zero p hp.top_constant x

/-- This covers both the same-order case and the first order above
the Taylor degree. The scale cancellation at j = r+1 is exact. -/
theorem local_error_order {r : ℕ} (M : MappedMesh Ω) (i : Fin M.n) (hq : 0 < q)
    (hr : r ≤ q) (hrq : q ≤ r+1)
    (hA : 0 < A) (hL : 0 < L) (hC : ∀ j, 0 < C j) (hnode : NodeRates d q C)
    (hH : 0 < H) (hu : H ≤ 1) (he : AffineControl (toRaw M i) H L)
    (hp : ModelOn (M.T i).forward (M.T i).refCell r A H) :
    (∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      dist (poly M q i x - (M.T i).forward x) (poly M q i y - (M.T i).forward y) ≤
        (A+A*C 1*L)*H^r*dist x y) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ q → ∀ x ∈ (M.T i).refCell,
      ‖iteratedFDeriv ℝ j (poly M q i) x‖ ≤ A + A*C j*L^j := by
  obtain ⟨p,hp,hv,hs,hj⟩ := hp
  let a := A*H^(r+1)
  have ha : 0 < a := mul_pos hA (pow_pos hH _)
  have hpq : VectorPolynomial q p := fun t => totalDegreeSpace_mono hr (hp t)
  obtain ⟨f,hf,hb,hrepr⟩ := normalized_remainder M i hq hpq ha hv
  let g := f ∘ (toRaw M i).symm
  have hg : ContDiff ℝ ⊤ g := (vector_poly_pullback hf (toRaw M i).symm).smooth
  have hjet (j : ℕ) (x : E d) (hx : x ∈ (M.T i).refCell) :
      ‖iteratedFDeriv ℝ j g x‖ ≤ C j * (L/H)^j :=
    (ChildAffine.iteratedFDeriv_comp_affine_norm f (toRaw M i).symm j x).trans
      (mul_le_mul (hnode f hf hb j _ (toRaw_into M i hx))
        (pow_le_pow_left₀ (norm_nonneg _) (control_symm he hH hL) j)
        (by positivity) (hC j).le)
  constructor
  · have hc : Convex ℝ (M.T i).refCell := by
      rw [M.refSimplex]
      exact convex_convexHull ℝ _
    have hLip : LipschitzOnWith ⟨C 1*(L/H),mul_nonneg (hC 1).le (by positivity)⟩ g
        (M.T i).refCell := by
      apply hc.lipschitzOnWith_of_nnnorm_fderiv_le (fun z _ => hg.differentiable (by simp) z)
      intro z hz
      change ‖fderiv ℝ g z‖ ≤ C 1*(L/H)
      simpa only [norm_iteratedFDeriv_one,pow_one] using hjet 1 z hz
    intro x hx y hy
    have heq (z : E d) : poly M q i z - (M.T i).forward z =
        (p z - (M.T i).forward z) + a • g z := by
      rw [hrepr]
      dsimp only [g]
      abel
    rw [heq x,heq y]
    apply (dist_add_add_le _ _ _ _).trans
    have hh : dist (a • g x) (a • g y) ≤ a*(C 1*(L/H)*dist x y) := by
      rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos ha,← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hLip.dist_le_mul x hx y hy) ha.le
    apply (add_le_add (hs x hx y hy) hh).trans_eq
    dsimp only [a]
    rw [pow_succ]
    field_simp [hH.ne']
  · intro j hj0 hjq x hx
    rw [hrepr]
    apply (add_smul_jet p g hp.smooth hg a ha.le j x).trans
    have hjr : j ≤ r+1 := hjq.trans hrq
    have hpj : ‖iteratedFDeriv ℝ j p x‖ ≤ A := by
      by_cases h : j ≤ r
      · exact hj j hj0 h x hx
      have hj' : j = r+1 := by omega
      rw [hj',hp.next_zero x,norm_zero]
      exact hA.le
    refine add_le_add hpj ((mul_le_mul_of_nonneg_left (hjet j x hx) ha.le).trans ?_)
    exact scale_cancel (q := r) hH hu hA hL hC hjr

/-- The lower-regularity branch still controls the qth derivative of
the degree-q interpolant on the actual child. -/
theorem local_lower_error (M : MappedMesh Ω) (i : Fin M.n) (hq : 2 ≤ q)
    (hA : 0 < A) (hL : 0 < L) (hC : ∀ j, 0 < C j) (hnode : NodeRates d q C)
    (hH : 0 < H) (hu : H ≤ 1) (he : AffineControl (toRaw M i) H L)
    (hp : ModelOn (M.T i).forward (M.T i).refCell (q-1) A H) :
    (∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      dist (poly M q i x - (M.T i).forward x) (poly M q i y - (M.T i).forward y) ≤
        (A+A*C 1*L)*H^(q-1)*dist x y) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ q → ∀ x ∈ (M.T i).refCell,
      ‖iteratedFDeriv ℝ j (poly M q i) x‖ ≤ A + A*C j*L^j := by
  exact local_error_order (r := q-1) (q := q) M i (by omega) (by omega) (by omega)
    hA hL hC hnode hH hu he hp

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
