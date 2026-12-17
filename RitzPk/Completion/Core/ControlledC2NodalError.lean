import RitzPk.Completion.Core.NormalizedInverseBounds
import RitzMain.Geometry.InterpolationEstimates

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.ControlledC2Nodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation CompatibleNodal
open Set Metric MeasureTheory Filter
open scoped Classical BigOperators NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The stated iterated second derivative bound controls the derivative
of the actual first derivative, using the Mathlib currying isometries. -/
theorem forward_fderiv_lipschitz (M : MappedMesh Ω) (i : Fin M.n)
    (G : RegularCellExtension (M.T i) 2) {C : ℝ} (hC : 0≤C)
    (hsecond : ∀ x∈(M.T i).refCell,
      ‖iteratedFDeriv ℝ 2 (M.T i).forward x‖≤C) :
    LipschitzOnWith ⟨C,hC⟩ (fderiv ℝ (M.T i).forward) (M.T i).refCell := by
  have hconv : Convex ℝ (M.T i).refCell := by
    rw [M.refSimplex i]
    exact convex_convexHull ℝ _
  have hreg : ContDiffOn ℝ 1 (fderiv ℝ (M.T i).forward) G.neighborhood :=
    G.regular.fderiv_of_isOpen G.neighborhood_open (by norm_num)
  have hd : ∀ x∈(M.T i).refCell,
      DifferentiableAt ℝ (fderiv ℝ (M.T i).forward) x := fun x hx =>
    (hreg.contDiffAt (G.neighborhood_open.mem_nhds (G.contains hx))).differentiableAt
      (by norm_num)
  have hb : ∀ x∈(M.T i).refCell,
      ‖fderiv ℝ (fderiv ℝ (M.T i).forward) x‖≤C := by
    intro x hx
    have he : ‖fderiv ℝ (fderiv ℝ (M.T i).forward) x‖ =
        ‖iteratedFDeriv ℝ 2 (M.T i).forward x‖ := by
      simpa only [norm_iteratedFDeriv_one] using
        (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := (M.T i).forward) (x := x) (n := 1))
    rw [he]
    exact hsecond x hx
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [dist_eq_norm] using!
    hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hd z hz).hasFDerivAt.hasFDerivWithinAt) hb hy hx

/-- An open C2 extension supplies an ordinary derivative at every point
of the closed reference simplex, including its entire boundary. -/
theorem forward_differentiable (M : MappedMesh Ω) (i : Fin M.n)
    (G : RegularCellExtension (M.T i) 2) {x : E d} (hx : x∈(M.T i).refCell) :
    DifferentiableAt ℝ (M.T i).forward x :=
  (G.regular.contDiffAt (G.neighborhood_open.mem_nhds (G.contains hx))).differentiableAt
    (by norm_num)

/-- The scalar nodal remainder retains both physical curvature of the
test and reference curvature of the genuine forward chart. -/
theorem reference_scalar_remainder_le (M : MappedMesh Ω) (i : Fin M.n)
    (G : RegularCellExtension (M.T i) 2) {C R : ℝ}
    (hC : 0≤C) (hR : 0≤R) (href : diam (M.T i).refCell≤R)
    (hsecond : ∀ y∈(M.T i).refCell,
      ‖iteratedFDeriv ℝ 2 (M.T i).forward y‖≤C*(diam (M.T i).cell)^2)
    {f : E d → ℝ} {B D : ℝ≥0} (hB : LipschitzWith B f)
    (hf : Differentiable ℝ f) (hD : LipschitzWith D (fderiv ℝ f))
    {x : E d} (hx : x∈(M.T i).cell) (a : Fin (d+1)) :
    ‖f (physicalVertex M i a)-f x-
      ((fderiv ℝ f x).comp (fderiv ℝ (M.T i).forward ((M.T i).inverse x)))
        (referenceBasis M i a-(M.T i).inverse x)‖ ≤
      ((D : ℝ)+(B : ℝ)*C*R^2)*(diam (M.T i).cell)^2 := by
  let y := (M.T i).inverse x
  let z := referenceBasis M i a
  let h := diam (M.T i).cell
  have hy : y∈(M.T i).refCell := (M.T i).mapsInverse hx
  have hz : z∈(M.T i).refCell := reference_vertex_mem M i a
  have hFyx : (M.T i).forward y=x := (M.T i).rightInverse hx
  have hdist : ‖physicalVertex M i a-x‖≤h := by
    simpa only [h,dist_eq_norm] using physical_vertex_distance M i hx a
  have hRefBounded : Bornology.IsBounded (M.T i).refCell := by
    rw [← referenceBasis_hull]
    exact ((finite_range (referenceBasis M i)).isCompact_convexHull ℝ).isBounded
  have hrefdist : ‖z-y‖≤R := by
    exact (show ‖z-y‖≤diam (M.T i).refCell by
      simpa only [dist_eq_norm] using dist_le_diam_of_mem hRefBounded hz hy).trans href
  have hscalar : ‖f (physicalVertex M i a)-f x-
      (fderiv ℝ f x) (physicalVertex M i a-x)‖≤(D : ℝ)*h^2 :=
    (first_order_remainder_le_of_lipschitz_fderiv
      (convex_univ : Convex ℝ (univ : Set (E d))) (fun t _ => hf t)
      hD.lipschitzOnWith (mem_univ x) (mem_univ (physicalVertex M i a))).trans
        (mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ (norm_nonneg _) diam_nonneg).mpr hdist) D.coe_nonneg)
  have hconv : Convex ℝ (M.T i).refCell := by
    rw [M.refSimplex i]
    exact convex_convexHull ℝ _
  have hforward : ‖(M.T i).forward z-x-
      (fderiv ℝ (M.T i).forward y) (z-y)‖≤C*h^2*R^2 := by
    have ht := first_order_remainder_le_of_lipschitz_fderiv hconv
      (fun t ht => forward_differentiable M i G ht)
      (forward_fderiv_lipschitz M i G (by positivity : 0≤C*h^2) hsecond) hy hz
    rw [hFyx] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) hR).mpr hrefdist) (by positivity))
  have he : f (physicalVertex M i a)-f x-
      ((fderiv ℝ f x).comp (fderiv ℝ (M.T i).forward y)) (z-y) =
      (f (physicalVertex M i a)-f x-(fderiv ℝ f x) (physicalVertex M i a-x)) +
      (fderiv ℝ f x) ((M.T i).forward z-x-
        (fderiv ℝ (M.T i).forward y) (z-y)) := by
    have hxz : (M.T i).forward z = physicalVertex M i a := rfl
    rw [hxz]
    simp only [physicalVertex,z,ContinuousLinearMap.comp_apply,map_sub]
    ring
  change ‖f (physicalVertex M i a)-f x-
    ((fderiv ℝ f x).comp (fderiv ℝ (M.T i).forward y)) (z-y)‖≤_
  rw [he]
  calc
    _ ≤ ‖f (physicalVertex M i a)-f x-
        (fderiv ℝ f x) (physicalVertex M i a-x)‖ +
        ‖(fderiv ℝ f x) ((M.T i).forward z-x-
          (fderiv ℝ (M.T i).forward y) (z-y))‖ := norm_add_le _ _
    _ ≤ (D : ℝ)*h^2+(B : ℝ)*(C*h^2*R^2) := by
      apply add_le_add hscalar
      exact ((fderiv ℝ f x).le_opNorm _).trans
        (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hB) hforward
          (norm_nonneg _) B.coe_nonneg)
    _ = ((D : ℝ)+(B : ℝ)*C*R^2)*h^2 := by ring

/-- The full reference nodal derivative is estimated after subtracting
the actual composed first derivative. All barycentric coefficients remain. -/
theorem reference_derivative_error_le (M : MappedMesh Ω) (i : Fin M.n)
    (G : RegularCellExtension (M.T i) 2) {C R r : ℝ}
    (hC : 0≤C) (hR : 0≤R) (hr : 0<r)
    (href : diam (M.T i).refCell≤R) (hball : r≤physicalInradius (M.T i).refCell)
    (hsecond : ∀ y∈(M.T i).refCell,
      ‖iteratedFDeriv ℝ 2 (M.T i).forward y‖≤C*(diam (M.T i).cell)^2)
    {f : E d → ℝ} {B D : ℝ≥0} (hB : LipschitzWith B f)
    (hf : Differentiable ℝ f) (hD : LipschitzWith D (fderiv ℝ f))
    {x : E d} (hx : x∈(M.T i).cell) :
    ‖nodalDerivative (referenceBasis M i) (f ∘ physicalVertex M i)-
      (fderiv ℝ f x).comp (fderiv ℝ (M.T i).forward ((M.T i).inverse x))‖ ≤
      (((d+1 : ℕ) : ℝ)/r)*((D : ℝ)+(B : ℝ)*C*R^2)*(diam (M.T i).cell)^2 := by
  let y := (M.T i).inverse x
  let Q := (fderiv ℝ f x).comp (fderiv ℝ (M.T i).forward y)
  let A : ℝ := ((D : ℝ)+(B : ℝ)*C*R^2)*(diam (M.T i).cell)^2
  have he := nodalDerivative_sub_firstOrder (referenceBasis M i)
    (f ∘ (M.T i).forward) y Q
  have hFyx : (M.T i).forward y=x := (M.T i).rightInverse hx
  simp only [Function.comp_apply,physicalVertex,hFyx] at he
  change ‖nodalDerivative (referenceBasis M i) (f ∘ physicalVertex M i)-Q‖≤_
  erw [he]
  calc
    _ ≤ ∑ a, ‖coordDerivative (referenceBasis M i) a‖*
        ‖f (physicalVertex M i a)-f x-Q (referenceBasis M i a-y)‖ :=
      nodalDerivative_norm_le _ _
    _ ≤ ∑ a : Fin (d+1), ‖coordDerivative (referenceBasis M i) a‖*A := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left
        (reference_scalar_remainder_le M i G hC hR href hsecond hB hf hD hx a)
        (norm_nonneg _)
    _ = (∑ a, ‖coordDerivative (referenceBasis M i) a‖)*A := by rw [Finset.sum_mul]
    _ ≤ (((d+1 : ℕ) : ℝ)/r)*A :=
      mul_le_mul_of_nonneg_right (reference_coord_sum_le M i hr hball) (by dsimp [A]; positivity)
    _ = _ := by dsimp [A]; ring

/-- Actual physical gradient error, on the same original curved cell.
Only the original first inverse derivative is used. -/
theorem ae_gradient_error_le (Rz : FixedRealization Ω) (i : Fin Rz.mesh.n)
    (G : RegularCellExtension (Rz.mesh.T i) 2) {C R r L : ℝ}
    (hC : 0≤C) (hR : 0≤R) (hr : 0<r) (hL : 0≤L)
    (href : diam (Rz.mesh.T i).refCell≤R)
    (hball : r≤physicalInradius (Rz.mesh.T i).refCell)
    (hsecond : ∀ y∈(Rz.mesh.T i).refCell,
      ‖iteratedFDeriv ℝ 2 (Rz.mesh.T i).forward y‖≤C*(diam (Rz.mesh.T i).cell)^2)
    (hinverse : ∀ᵐ x ∂volume.restrict (Rz.mesh.T i).cell,
      diam (Rz.mesh.T i).cell*‖fderiv ℝ (Rz.mesh.T i).inverse x‖≤L)
    {f : E d → ℝ} {B D : ℝ≥0} (hB : LipschitzWith B f)
    (hf : Differentiable ℝ f) (hD : LipschitzWith D (fderiv ℝ f)) :
    ∀ᵐ x ∂volume.restrict (Rz.mesh.T i).cell,
      ‖gradient (interpolant Rz.mesh f) x-gradient f x‖ ≤
        ((((d+1 : ℕ) : ℝ)/r)*((D : ℝ)+(B : ℝ)*C*R^2)*L)*
          diam (Rz.mesh.T i).cell := by
  filter_upwards [ae_interpolant_fderiv Rz f i,ae_inverse_differentiable Rz i,
    ae_cell_interior Rz i,hinverse] with x hI hDx hx hInv
  have hxc : x∈(Rz.mesh.T i).cell := interior_subset hx
  let y := (Rz.mesh.T i).inverse x
  let Q := (fderiv ℝ f x).comp (fderiv ℝ (Rz.mesh.T i).forward y)
  let N := nodalDerivative (referenceBasis Rz.mesh i) (f ∘ physicalVertex Rz.mesh i)
  have hFG : (fderiv ℝ (Rz.mesh.T i).forward y).comp
      (fderiv ℝ (Rz.mesh.T i).inverse x)=ContinuousLinearMap.id ℝ (E d) := by
    have hcomp := (forward_differentiable Rz.mesh i G
      ((Rz.mesh.T i).mapsInverse hxc)).hasFDerivAt.comp x hDx.hasFDerivAt
    have hloc : (Rz.mesh.T i).forward ∘ (Rz.mesh.T i).inverse =ᶠ[𝓝 x] id := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with z hz
      exact (Rz.mesh.T i).rightInverse hz
    exact hcomp.unique ((hasFDerivAt_id x).congr_of_eventuallyEq hloc)
  have he : fderiv ℝ (interpolant Rz.mesh f) x-fderiv ℝ f x =
      (N-Q).comp (fderiv ℝ (Rz.mesh.T i).inverse x) := by
    rw [hI]
    ext v
    have hid := congrArg (fun A : E d →L[ℝ] E d => A v) hFG
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hid
    simp only [N,Q,ContinuousLinearMap.sub_apply,ContinuousLinearMap.comp_apply,hid]
  have hb := reference_derivative_error_le Rz.mesh i G hC hR hr href hball
    hsecond hB hf hD hxc
  have hn : ‖gradient (interpolant Rz.mesh f) x-gradient f x‖ =
      ‖fderiv ℝ (interpolant Rz.mesh f) x-fderiv ℝ f x‖ := by
    simp only [gradient,← map_sub,LinearIsometryEquiv.norm_map]
  rw [hn,he]
  calc
    _ ≤ ‖N-Q‖*‖fderiv ℝ (Rz.mesh.T i).inverse x‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ((((d+1 : ℕ) : ℝ)/r)*((D : ℝ)+(B : ℝ)*C*R^2)*
        (diam (Rz.mesh.T i).cell)^2)*‖fderiv ℝ (Rz.mesh.T i).inverse x‖ :=
      mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = ((((d+1 : ℕ) : ℝ)/r)*((D : ℝ)+(B : ℝ)*C*R^2)*
        diam (Rz.mesh.T i).cell)*
        (diam (Rz.mesh.T i).cell*‖fderiv ℝ (Rz.mesh.T i).inverse x‖) := by ring
    _ ≤ ((((d+1 : ℕ) : ℝ)/r)*((D : ℝ)+(B : ℝ)*C*R^2)*
        diam (Rz.mesh.T i).cell)*L :=
      mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = _ := by ring

end RitzPk.Completion.ControlledC2Nodal
