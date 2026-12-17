import RitzPk.Completion.Core.CompatibleNodalAssembly
import RitzMain.Geometry.InterpolationEstimates
import RitzMain.Realization.InradiusBarycentricDerivative

/-!
# Secant errors on one closed curved simplex

All derivatives used for the physical residual are within the closed
piece, even at a shared face. The local affine interpolation uses the
original simplex of the supplied mesh. The derivative Lipschitz constant
is allowed to vary with the cell and its reference scaling.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Prism
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open Set Metric Filter
open scoped BigOperators NNReal Topology

variable {d : ℕ} {U : TopologicalSpace.Opens (E d)}
  {M : MappedMesh U} {H C L : ℝ≥0} {Y : E d → E d}

/-- An algebraic left inverse of the forward differential is the
within-cell derivative of the actual inverse. The inverse outside the
closed piece is never differentiated. -/
theorem inverse_within (T : MappedCell d) {x : E d} (hx : x ∈ T.cell)
    {B : ℝ≥0} (hB : LipschitzOnWith B T.inverse T.cell)
    (hd : DifferentiableAt ℝ T.forward (T.inverse x))
    (A : E d →L[ℝ] E d)
    (ha : ∀ v, A (fderiv ℝ T.forward (T.inverse x) v) = v) :
    HasFDerivWithinAt T.inverse A T.cell x := by
  let K : ℝ := (‖A‖ + 1) * ((B : ℝ) + 1)
  have hK : 0 < K := by unfold K; positivity
  have hbound : ‖A‖ * (B : ℝ) ≤ K := by
    unfold K
    nlinarith [norm_nonneg A, B.coe_nonneg]
  have ht : Tendsto T.inverse (𝓝[T.cell] x) (𝓝 (T.inverse x)) :=
    T.inverseCont x hx
  apply HasFDerivWithinAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have he : 0 < ε / K := div_pos hε hK
  filter_upwards [ht.eventually (hd.hasFDerivAt.isLittleO.def he),
    self_mem_nhdsWithin] with y hy hyT
  let v := T.inverse y - T.inverse x
  let D := fderiv ℝ T.forward (T.inverse x)
  have hr : ‖y - x - D v‖ ≤ ε / K * ‖v‖ := by
    change ‖T.forward (T.inverse y) - T.forward (T.inverse x) - D v‖ ≤
      ε / K * ‖v‖ at hy
    rwa [T.rightInverse hyT,T.rightInverse hx] at hy
  have hv : ‖v‖ ≤ (B : ℝ) * ‖y-x‖ := by
    simpa only [v,dist_eq_norm] using hB.dist_le_mul y hyT x hx
  have heq : A (y-x-D v) = A (y-x) - v := by
    rw [map_sub, show A (D v) = v from ha v]
  calc
    ‖v - A (y-x)‖ = ‖A (y-x-D v)‖ := by rw [heq,norm_sub_rev]
    _ ≤ ‖A‖ * ‖y-x-D v‖ := A.le_opNorm _
    _ ≤ ‖A‖ * (ε / K * ((B : ℝ) * ‖y-x‖)) :=
      mul_le_mul_of_nonneg_left
        (hr.trans (mul_le_mul_of_nonneg_left hv he.le)) (norm_nonneg _)
    _ = (‖A‖ * (B : ℝ)) * (ε / K * ‖y-x‖) := by ring
    _ ≤ K * (ε / K * ‖y-x‖) :=
      mul_le_mul_of_nonneg_right hbound (mul_nonneg he.le (norm_nonneg _))
    _ = ε * ‖y-x‖ := by rw [← mul_assoc,mul_div_cancel₀ _ hK.ne']

/-- Invariant budgets under scalar rescaling of the reference chart.
No field involves the interpolant or its error. -/
structure CellRegular (M : MappedMesh U) (H C L : ℝ≥0) : Prop where
  smooth : ∀ i x, x ∈ (M.T i).refCell → DifferentiableAt ℝ (M.T i).forward x
  curvature : ∀ i, ∃ K : ℝ≥0,
    LipschitzOnWith K (fderiv ℝ (M.T i).forward) (M.T i).refCell ∧
      (K : ℝ) * diam (M.T i).refCell ^ 2 ≤ (↑(C * H^2) : ℝ)
  inverse : ∀ i x, x ∈ (M.T i).cell → ∃ A : E d →L[ℝ] E d,
    HasFDerivWithinAt (M.T i).inverse A (M.T i).cell x ∧
      (∑ j, ‖coordDerivative (CompatibleNodal.referenceBasis M i) j‖) *
        ‖A‖ * (H : ℝ) ≤ (L : ℝ)

/-- A sufficient geometric condition. The Lipschitz constants for the
inverse maps may vary with the cell. Only the scaled operator budget
enters the estimate. -/
theorem regular_of_shape {Γ J : ℝ≥0}
    (hd : ∀ i x, x ∈ (M.T i).refCell → DifferentiableAt ℝ (M.T i).forward x)
    (hK : ∀ i, ∃ K : ℝ≥0,
      LipschitzOnWith K (fderiv ℝ (M.T i).forward) (M.T i).refCell ∧
        (K : ℝ) * diam (M.T i).refCell ^ 2 ≤ (↑(C * H^2) : ℝ))
    (hshape : ∀ i, 0 < physicalInradius (M.T i).refCell ∧
      diam (M.T i).refCell / physicalInradius (M.T i).refCell ≤ (Γ : ℝ))
    (hLip : ∀ i, ∃ B : ℝ≥0, LipschitzOnWith B (M.T i).inverse (M.T i).cell)
    (hA : ∀ i x, x ∈ (M.T i).cell → ∃ A : E d →L[ℝ] E d,
      (∀ v, A (fderiv ℝ (M.T i).forward ((M.T i).inverse x) v) = v) ∧
      ‖A‖ * (H : ℝ) ≤ (J : ℝ) * diam (M.T i).refCell) :
    CellRegular M H C (((d+1 : ℕ) : ℝ≥0) * Γ * J) := by
  refine ⟨hd,hK,?_⟩
  intro i x hx
  obtain ⟨B,hB⟩ := hLip i
  obtain ⟨A,ha,hsize⟩ := hA i x hx
  refine ⟨A,inverse_within (M.T i) hx hB
    (hd i _ ((M.T i).mapsInverse hx)) A ha,?_⟩
  let b := CompatibleNodal.referenceBasis M i
  let D := diam (M.T i).refCell
  let G := ∑ j, ‖coordDerivative b j‖
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcoord : G * D ≤ ((d+1 : ℕ) : ℝ) * (Γ : ℝ) := by
    have hb : convexHull ℝ (range b) = (M.T i).refCell :=
      CompatibleNodal.referenceBasis_hull M i
    have h := sum_coordDerivative_mul_diam_le_of_shape b (Γ := (Γ : ℝ))
      (by rw [hb]; exact (hshape i).1) (by rw [hb]; exact (hshape i).2)
    simpa only [G,D,hb,Fintype.card_fin] using h
  calc
    G * ‖A‖ * (H : ℝ) = G * (‖A‖ * (H : ℝ)) := mul_assoc _ _ _
    _ ≤ G * ((J : ℝ) * D) := mul_le_mul_of_nonneg_left hsize hG
    _ = G * D * (J : ℝ) := by ring
    _ ≤ ((d+1 : ℕ) : ℝ) * (Γ : ℝ) * (J : ℝ) :=
      mul_le_mul_of_nonneg_right hcoord J.coe_nonneg
    _ = (↑(((d+1 : ℕ) : ℝ≥0) * Γ * J) : ℝ) := by simp

/-- Vector-valued secant error in actual physical coordinates. Only the
values of the glued map on this cell enter the within derivative. -/
theorem CellRegular.local_bounds (h : CellRegular M H C L)
    (hY : ∀ i x, x ∈ (M.T i).cell →
      Y x = nodal (CompatibleNodal.referenceBasis M i)
        (CompatibleNodal.physicalVertex M i) ((M.T i).inverse x))
    (i : Fin M.n) (x : E d) (hx : x ∈ (M.T i).cell) :
    ‖Y x - x‖ ≤ (↑(C * H^2) : ℝ) ∧
    ∃ A : E d →L[ℝ] E d, HasFDerivWithinAt (fun y => Y y - y) A (M.T i).cell x ∧
      ‖A‖ ≤ (↑(L * C * H) : ℝ) := by
  let T := M.T i
  let b := CompatibleNodal.referenceBasis M i
  let u := T.inverse x
  let p := nodal b (T.forward ∘ b)
  let D := diam T.refCell
  let G := ∑ j, ‖coordDerivative b j‖
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb : convexHull ℝ (range b) = T.refCell :=
    CompatibleNodal.referenceBasis_hull M i
  have hu : u ∈ T.refCell := T.mapsInverse hx
  have hu' : u ∈ convexHull ℝ (range b) := by rw [hb]; exact hu
  have hv : ∀ j, b j ∈ T.refCell := CompatibleNodal.reference_vertex_mem M i
  have hc : Convex ℝ T.refCell := by rw [← hb]; exact convex_convexHull ℝ _
  have hd (j : Fin (d+1)) : ‖b j-u‖ ≤ D := by
    simpa only [dist_eq_norm,D] using dist_le_diam_of_mem T.boundedRef (hv j) hu
  obtain ⟨K,hK,hcurv⟩ := h.curvature i
  obtain ⟨A,hA,hbudget⟩ := h.inverse i x hx
  have heq (y : E d) (hy : y ∈ T.cell) :
      Y y - y = p (T.inverse y) - T.forward (T.inverse y) := by
    rw [T.rightInverse hy]
    exact congrArg (fun z => z - y) (hY i y hy)
  constructor
  · rw [heq x hx]
    exact (nodal_error_le_quadratic hc (h.smooth i) hK b hv hu'
      Metric.diam_nonneg hd).trans hcurv
  let R := fderiv ℝ p u - fderiv ℝ T.forward u
  have hp : HasFDerivAt (p : E d → E d) (fderiv ℝ p u) u :=
    (nodal_hasFDerivAt b (T.forward ∘ b) u).differentiableAt.hasFDerivAt
  have hr : HasFDerivWithinAt (fun z => p z - T.forward z) R T.refCell (T.inverse x) :=
    (hp.sub (h.smooth i u hu).hasFDerivAt).hasFDerivWithinAt
  refine ⟨R.comp A,?_,?_⟩
  · exact (hr.comp x hA T.mapsInverse).congr' heq hx
  have hD : ‖R‖ ≤ G * ((K : ℝ) * D^2) :=
    nodal_fderiv_error_le_quadratic hc (h.smooth i) hK b hv hu'
      Metric.diam_nonneg hd
  calc
    ‖R.comp A‖ ≤ ‖R‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (G * (↑(C * H^2) : ℝ)) * ‖A‖ :=
      mul_le_mul_of_nonneg_right
        (hD.trans (mul_le_mul_of_nonneg_left hcurv hG)) (norm_nonneg _)
    _ = (G * ‖A‖ * (H : ℝ)) * ((C : ℝ) * (H : ℝ)) := by push_cast; ring
    _ ≤ (L : ℝ) * ((C : ℝ) * (H : ℝ)) :=
      mul_le_mul_of_nonneg_right hbudget (mul_nonneg C.coe_nonneg H.coe_nonneg)
    _ = (↑(L * C * H) : ℝ) := by simp only [NNReal.coe_mul,mul_assoc]

end RitzPk.Completion.Geometry.Prism
