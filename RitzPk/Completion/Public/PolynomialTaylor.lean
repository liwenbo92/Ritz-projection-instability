import RitzPk.Completion.Public.PolynomialNodalGluing
import RitzPk.Completion.Geometry.SuppliedChildAffineDerivatives

/-!
# A local polynomial model on the original finite collection of charts

Use raw reference coordinates for Taylor remainders. The canonical
simplex enters only to estimate the interpolant of those remainders.
All powers are paid at the diameter of the affected child first.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed Set Metric Filter
open scoped Classical Topology NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {M : MappedMesh Ω} {i : Fin M.n} {A H : ℝ}

def VectorPolynomial (q : ℕ) (p : E d → E d) : Prop :=
  ∀ l, (fun x => p x l) ∈ totalDegreeSpace d q

theorem VectorPolynomial.smooth {p : E d → E d} (hp : VectorPolynomial q p) :
    ContDiff ℝ ⊤ p := by
  have he : p = fun x => ∑ t : Fin d, p x t • EuclideanSpace.basisFun (Fin d) ℝ t := by
    funext x
    simpa only [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (p x)).symm
  rw [he]
  exact ContDiff.sum fun t _ => (PolynomialNodal.top_polynomial (hp t)).smul contDiff_const

theorem add_smul_jet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f g : E d → V) (hf : ContDiff ℝ ⊤ f) (hg : ContDiff ℝ ⊤ g)
    (a : ℝ) (ha : 0 ≤ a) (j : ℕ) (x : E d) :
    ‖iteratedFDeriv ℝ j (fun y => f y + a • g y) x‖ ≤
      ‖iteratedFDeriv ℝ j f x‖ + a * ‖iteratedFDeriv ℝ j g x‖ := by
  induction j generalizing V with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map]
    exact (norm_add_le _ _).trans (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha])
  | succ j ih =>
    have hc : fderiv ℝ (fun y => f y + a • g y) =
        fun y => fderiv ℝ f y + a • fderiv ℝ g y := by
      funext y
      exact (((hf.differentiable (by simp) y).hasFDerivAt).add
        ((hg.differentiable (by simp) y).hasFDerivAt.const_smul a)).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
      LinearIsometryEquiv.norm_map,hc]
    exact ih (fderiv ℝ f) (fderiv ℝ g) (hf.fderiv_right le_top) (hg.fderiv_right le_top)

/-- The only scale in the approximation premise is in a single initial
chart. The radius can depend on the fixed reconstruction. -/
def ModelOn (F : E d → E d) (S : Set (E d)) (q : ℕ) (A H : ℝ) : Prop :=
  ∃ p : E d → E d, VectorPolynomial q p ∧
    (∀ x ∈ S, dist (F x) (p x) ≤ A * H^(q+1)) ∧
    (∀ x ∈ S, ∀ y ∈ S, dist (p x-F x) (p y-F y) ≤ A * H^q * dist x y) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ q → ∀ x ∈ S, ‖iteratedFDeriv ℝ j p x‖ ≤ A

def TaylorCharts (R : FixedRealization Ω) (q : ℕ) : Prop :=
  ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ i : Fin R.mesh.n, ∀ S ⊆ (R.mesh.T i).refCell,
    Convex ℝ S → S.Nonempty → diam S ≤ δ →
      ModelOn (R.mesh.T i).forward S q A (diam S)

theorem affine_model (M : MappedMesh Ω) (i : Fin M.n)
    (ha : M.WholeMapAffine i) (hq : 0 < q) (hA : 0 < A)
    (hc : ∀ f : E d →ᵃ[ℝ] E d, EqOn (M.T i).forward f (M.T i).refCell →
      ∀ j : ℕ, 1 ≤ j → j ≤ q → ∀ x ∈ (M.T i).refCell,
        ‖iteratedFDeriv ℝ j f x‖ ≤ A)
    {S : Set (E d)} (hs : S ⊆ (M.T i).refCell) :
    ModelOn (M.T i).forward S q A (diam S) := by
  obtain ⟨f,hf⟩ := ha
  refine ⟨f,?_,?_,?_,fun j hj hj' x hx => hc f hf j hj hj' x (hs hx)⟩
  · intro t
    exact totalDegreeSpace_mono hq
      (affineMap_mem_totalDegree_one ((Host.coordinateLinear t).toAffineMap.comp f))
  · intro x hx
    rw [hf (hs hx),dist_self]
    exact mul_nonneg hA.le (pow_nonneg diam_nonneg _)
  · intro x hx y hy
    rw [hf (hs hx),hf (hs hy),sub_self,sub_self,dist_self]
    exact mul_nonneg (mul_nonneg hA.le (pow_nonneg diam_nonneg _)) dist_nonneg

def NodeRates (d q : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ f : E d → E d, VectorPolynomial q f →
    (∀ a : BaryIndex d q, ‖f (latticeNode (FixedGrid.canonicalBasis d) a)‖ ≤ 1) →
    ∀ j : ℕ, ∀ x ∈ affineBasisHull (FixedGrid.canonicalBasis d),
      ‖iteratedFDeriv ℝ j f x‖ ≤ C j

def AffineControl (e : E d ≃ᵃ[ℝ] E d) (H L : ℝ) : Prop :=
  ∀ x y, (H/L)*dist x y ≤ dist (e x) (e y) ∧ dist (e x) (e y) ≤ L*H*dist x y

theorem control_symm {e : E d ≃ᵃ[ℝ] E d} {L : ℝ} (h : AffineControl e H L)
    (hH : 0 < H) (hL : 0 < L) :
    ‖e.symm.linear.toContinuousLinearMap‖ ≤ L/H := by
  apply ChildAffine.linear_norm_of_dist e.symm (div_pos hL hH).le
  intro x y
  have hh := (h (e.symm x) (e.symm y)).1
  rw [e.apply_symm_apply,e.apply_symm_apply] at hh
  rw [div_mul_eq_mul_div, le_div_iff₀ hH]
  rw [div_mul_eq_mul_div, div_le_iff₀ hL] at hh
  nlinarith only [hh]

theorem toRaw_into (M : MappedMesh Ω) (i : Fin M.n) {x : E d}
    (hx : x ∈ (M.T i).refCell) :
    (toRaw M i).symm x ∈ affineBasisHull (FixedGrid.canonicalBasis d) := by
  rw [← change_hull] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  simpa using hz

/-- Exact normalization of the difference polynomial. Only its nodal
samples are needed. The degree q is independent of trial degree k. -/
theorem normalized_remainder (M : MappedMesh Ω) (i : Fin M.n) (hq : 0 < q)
    {p : E d → E d} (hp : VectorPolynomial q p) {a : ℝ} (ha : 0 < a)
    (he : ∀ x ∈ (M.T i).refCell, dist ((M.T i).forward x) (p x) ≤ a) :
    ∃ f : E d → E d, VectorPolynomial q f ∧
      (∀ b : BaryIndex d q, ‖f (latticeNode (FixedGrid.canonicalBasis d) b)‖ ≤ 1) ∧
      poly M q i = fun z => p z + a • (f ∘ (toRaw M i).symm) z := by
  let e := toRaw M i
  let f (x : E d) := a⁻¹ • (poly M q i (e x) - p (e x))
  refine ⟨f,?_,?_,?_⟩
  · intro t
    have hcoord : (fun x => poly M q i x t) ∈ totalDegreeSpace d q := by
      simp_rw [poly_apply]
      exact (FullMappedNodal.referencePiece M q (fun y => y t) i).property
    exact (totalDegreeSpace d q).smul_mem a⁻¹
      (totalDegree_comp_affine ((totalDegreeSpace d q).sub_mem hcoord (hp t)) e.toAffineMap)
  · intro b
    let z := latticeNode (CompatibleNodal.referenceBasis M i) b
    have hz : z ∈ (M.T i).refCell := by
      rw [← CompatibleNodal.referenceBasis_hull]
      exact latticeNode_mem _ hq b
    have hez : e (latticeNode (FixedGrid.canonicalBasis d) b) = z :=
      CoordinateNecessity.basisEquiv_latticeNode _ _ hq b
    dsimp only [f]
    rw [hez,show poly M q i z = (M.T i).forward z from poly_node M hq i b,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),← dist_eq_norm,
      ← div_eq_inv_mul,div_le_one ha]
    exact he z hz
  · funext z
    change poly M q i z = p z + a • (a⁻¹ • (poly M q i (e (e.symm z)) - p (e (e.symm z))))
    rw [e.apply_symm_apply,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    abel

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
