import RitzPk.Completion.Core.CompatibleNodalAssembly
import RitzMain.Geometry.InterpolationEstimates
import RitzMain.Realization.InradiusBarycentricDerivative

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Prism
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open Set Metric
open scoped BigOperators NNReal

variable {d : ℕ} {U : TopologicalSpace.Opens (E d)}
  {M : MappedMesh U} {i : Fin M.n} {H C L : ℝ≥0} {Y : E d → E d}

/-- Scale-invariant forward curvature and inverse metric budgets. -/
structure OuterCellRegular (M : MappedMesh U) (i : Fin M.n) (H C L : ℝ≥0) : Prop where
  smooth : ∀ x, x ∈ (M.T i).refCell → DifferentiableAt ℝ (M.T i).forward x
  curvature : ∃ K : ℝ≥0,
    LipschitzOnWith K (fderiv ℝ (M.T i).forward) (M.T i).refCell ∧
      (K : ℝ) * diam (M.T i).refCell ^ 2 ≤ (↑(C * H^2) : ℝ)
  inverse : ∃ B : ℝ≥0, LipschitzOnWith B (M.T i).inverse (M.T i).cell ∧
    (∑ j, ‖coordDerivative (CompatibleNodal.referenceBasis M i) j‖) *
      (B : ℝ) * (H : ℝ) ≤ (L : ℝ)

/-- The ordinary reference shape ratio and a scaled inverse Lipschitz
bound suffice. The reference simplex can depend on the cell. -/
theorem OuterCellRegular.of_shape {Γ J : ℝ≥0}
    (hd : ∀ x, x ∈ (M.T i).refCell → DifferentiableAt ℝ (M.T i).forward x)
    (hK : ∃ K : ℝ≥0,
      LipschitzOnWith K (fderiv ℝ (M.T i).forward) (M.T i).refCell ∧
        (K : ℝ) * diam (M.T i).refCell ^ 2 ≤ (↑(C * H^2) : ℝ))
    (hshape : 0 < physicalInradius (M.T i).refCell ∧
      diam (M.T i).refCell / physicalInradius (M.T i).refCell ≤ (Γ : ℝ))
    (hLip : ∃ B : ℝ≥0, LipschitzOnWith B (M.T i).inverse (M.T i).cell ∧
      (B : ℝ) * (H : ℝ) ≤ (J : ℝ) * diam (M.T i).refCell) :
    OuterCellRegular M i H C (((d+1 : ℕ) : ℝ≥0) * Γ * J) := by
  obtain ⟨B,hB,hsize⟩ := hLip
  refine ⟨hd,hK,B,hB,?_⟩
  let b := CompatibleNodal.referenceBasis M i
  let D := diam (M.T i).refCell
  let G := ∑ j, ‖coordDerivative b j‖
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcoord : G * D ≤ ((d+1 : ℕ) : ℝ) * (Γ : ℝ) := by
    have hb : convexHull ℝ (range b) = (M.T i).refCell :=
      CompatibleNodal.referenceBasis_hull M i
    have hc := sum_coordDerivative_mul_diam_le_of_shape b (Γ := (Γ : ℝ))
      (by rw [hb]; exact hshape.1) (by rw [hb]; exact hshape.2)
    simpa only [G,D,hb,Fintype.card_fin] using hc
  calc
    G * (B : ℝ) * (H : ℝ) = G * ((B : ℝ) * (H : ℝ)) := mul_assoc _ _ _
    _ ≤ G * ((J : ℝ) * D) := mul_le_mul_of_nonneg_left hsize hG
    _ = G * D * (J : ℝ) := by ring
    _ ≤ ((d+1 : ℕ) : ℝ) * (Γ : ℝ) * (J : ℝ) :=
      mul_le_mul_of_nonneg_right hcoord J.coe_nonneg
    _ = (↑(((d+1 : ℕ) : ℝ≥0) * Γ * J) : ℝ) := by simp

/-- Supremum and two-point estimates for the physical residual, valid
right up to every closed face. No segment in the physical cell is used. -/
theorem OuterCellRegular.bounds (h : OuterCellRegular M i H C L)
    (hY : ∀ x, x ∈ (M.T i).cell →
      Y x = nodal (CompatibleNodal.referenceBasis M i)
        (CompatibleNodal.physicalVertex M i) ((M.T i).inverse x)) :
    (∀ x, x ∈ (M.T i).cell → ‖Y x - x‖ ≤ (↑(C * H^2) : ℝ)) ∧
    LipschitzOnWith (L * C * H) (fun y => Y y - y) (M.T i).cell := by
  let T := M.T i
  let b := CompatibleNodal.referenceBasis M i
  let p := nodal b (T.forward ∘ b)
  let D := diam T.refCell
  let G := ∑ j, ‖coordDerivative b j‖
  have hG : 0 ≤ G := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb : convexHull ℝ (range b) = T.refCell :=
    CompatibleNodal.referenceBasis_hull M i
  have hu' (u : E d) (hu : u ∈ T.refCell) : u ∈ convexHull ℝ (range b) := by
    rw [hb]
    exact hu
  have hv : ∀ j, b j ∈ T.refCell := CompatibleNodal.reference_vertex_mem M i
  have hc : Convex ℝ T.refCell := by rw [← hb]; exact convex_convexHull ℝ _
  have hd (u : E d) (hu : u ∈ T.refCell) (j : Fin (d+1)) : ‖b j-u‖ ≤ D := by
    simpa only [dist_eq_norm,D] using dist_le_diam_of_mem T.boundedRef (hv j) hu
  obtain ⟨K,hK,hcurv⟩ := h.curvature
  obtain ⟨B,hB,hbudget⟩ := h.inverse
  let r := fun u => p u - T.forward u
  have heq (x : E d) (hx : x ∈ T.cell) : Y x - x = r (T.inverse x) := by
    dsimp only [r]
    rw [T.rightInverse hx]
    exact congrArg (fun z => z - x) (hY x hx)
  constructor
  · intro x hx
    rw [heq x hx]
    have hu := T.mapsInverse hx
    exact (nodal_error_le_quadratic hc h.smooth hK b hv (hu' _ hu)
      Metric.diam_nonneg (hd _ hu)).trans hcurv
  let R := fun u => fderiv ℝ p u - fderiv ℝ T.forward u
  have hr (u : E d) (hu : u ∈ T.refCell) :
      HasFDerivWithinAt r (R u) T.refCell u := by
    have hp : HasFDerivAt (p : E d → E d) (fderiv ℝ p u) u :=
      (nodal_hasFDerivAt b (T.forward ∘ b) u).differentiableAt.hasFDerivAt
    exact (hp.sub (h.smooth u hu).hasFDerivAt).hasFDerivWithinAt
  have hbound (u : E d) (hu : u ∈ T.refCell) : ‖R u‖ ≤ G * (↑(C * H^2) : ℝ) :=
    (nodal_fderiv_error_le_quadratic hc h.smooth hK b hv (hu' u hu)
      Metric.diam_nonneg (hd u hu)).trans (mul_le_mul_of_nonneg_left hcurv hG)
  have hscale : G * (↑(C * H^2) : ℝ) * (B : ℝ) ≤ (↑(L*C*H) : ℝ) := by
    calc
      _ = (G * (B : ℝ) * (H : ℝ)) * ((C : ℝ) * (H : ℝ)) := by push_cast; ring
      _ ≤ (L : ℝ) * ((C : ℝ) * (H : ℝ)) :=
        mul_le_mul_of_nonneg_right hbudget (mul_nonneg C.coe_nonneg H.coe_nonneg)
      _ = _ := by simp only [NNReal.coe_mul,mul_assoc]
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [heq x hx,heq y hy]
  calc
    dist (r (T.inverse x)) (r (T.inverse y))
      ≤ G * (↑(C * H^2) : ℝ) * dist (T.inverse x) (T.inverse y) := by
        rw [dist_eq_norm,dist_eq_norm]
        exact hc.norm_image_sub_le_of_norm_hasFDerivWithin_le hr hbound
          (T.mapsInverse hy) (T.mapsInverse hx)
    _ ≤ G * (↑(C * H^2) : ℝ) * ((B : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left (hB.dist_le_mul x hx y hy)
        (mul_nonneg hG (C * H^2).coe_nonneg)
    _ = G * (↑(C * H^2) : ℝ) * (B : ℝ) * dist x y := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale dist_nonneg

end RitzPk.Completion.Geometry.Prism
