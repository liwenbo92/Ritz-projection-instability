import RitzPk.ProductV5Local
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

open RitzMain.Geometry AffineInterpolation CornerV5 LocalEnergy Completion Polygon
namespace Assembly
variable {ι : Type} (P : Polygon Ω ι) (M : BoundaryFittedMesh Ω)
variable (hΩ : Bornology.IsBounded (Ω : Set V)) {κ : ℝ}
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "H" => M.maxDiameter
local notation "L" => (1+|Real.log M.minDiameter|)
local notation "μ" => volume.restrict (Ω : Set V)
local notation "Aff" => V →ᵃ[ℝ] ℝ

theorem cell_gradient (t : T) {u : H01 Ω} (hf : ContDiff ℝ ∞ f)
    (hu : H01_value Ω u =ᵐ[volume.restrict (cell t)] f) :
    H01_gradient Ω u =ᵐ[volume.restrict (cell t)] gradient f := by
  rw [convex_restrictVolume_eq_interior (cell t) (convex_convexHull ℝ _)] at hu ⊢
  exact weakGradient_eq_smoothGradient_ae_on u.val (H01_hasWeakGradientL2 Ω u.property)
    isOpen_interior f (hf.of_le (by simp)) hu

theorem cell_data (s : SmoothData Ω) (w : F) (t : T) :
    let e := s.u-w.val
    ∃ p : Aff, EqOn (rep hΩ M w) p (cell t) ∧
      H01_value Ω e =ᵐ[volume.restrict (cell t)] (s.f - ⇑p) ∧
      H01_gradient Ω e =ᵐ[volume.restrict (cell t)] gradient (s.f - ⇑p) := by
  obtain ⟨p,hp⟩ := cell_affine hΩ M w t
  have hv : H01_value Ω (s.u-w.val) =ᵐ[volume.restrict (cell t)] (s.f - ⇑p) := by
    rw [map_sub]
    filter_upwards [on_cell M t s.value,ae_restrict_of_ae (rep_exists M w hΩ).choose_spec.2,
      ae_restrict_of_ae (Lp.coeFn_sub (H01_value Ω s.u) (H01_value Ω w.val)),
      ae_restrict_mem (simplicialTopCellHull_measurableSet M.complex t)] with x hx hy he ht
    change H01_value Ω w.val x = rep hΩ M w x at hy
    rw [he,Pi.sub_apply,hx,hy,hp ht,Pi.sub_apply]
  exact ⟨p,hp,hv,cell_gradient M t (s.smooth.sub (affine_smooth p)) hv⟩

include hΩ in
theorem local_square (hk : M.ShapeBound κ) (s : SmoothData Ω) (w : F) (z : V)
    (v : H01 Ω) (hv : H01_value Ω v =ᵐ[volume]
      fun x => ‖x-z‖^2 * H01_value Ω (s.u-w.val) x)
    (I : F) (t : T)
    (hi : EqOn (rep hΩ M I) (physicalCellNodalAffine M.complex
      (weight z * (s.f - rep hΩ M w)) t) (cell t))
    {b : ℝ} (hb : H^2 ≤ b) (hr : ∀ x ∈ cell t, ‖x-z‖^2 ≤ b) :
    (∫ x in cell t, ‖H01_gradient Ω (v-I.val) x‖^2) ≤
      27*κ^2 * (128*b*(∫ x in cell t, density M s (s.u-w.val) z x)) := by
  obtain ⟨p,hp,he,hg⟩ := cell_data M hΩ s w t
  let q := s.f - ⇑p
  have hq : ContDiff ℝ ∞ q := s.smooth.sub (affine_smooth p)
  have hw : ContDiff ℝ ∞ (weight z * q) := (den_smooth z 0).mul hq
  have hu : H01_value Ω v =ᵐ[volume.restrict (cell t)] (weight z * q) := by
    filter_upwards [he,ae_restrict_of_ae hv] with x hx hy
    rw [hy,hx,Pi.mul_apply,weight_eq]
  have hEq : EqOn (weight z * (s.f - rep hΩ M w)) (weight z * q) (cell t) := by
    intro x hx
    simp [q,hp hx]
  have hd := grad_cell M hΩ t (cell_gradient M t hw hu) hi hEq hw hk
  have hK := simplicialTopCellHull_isCompact M.complex t
  have hle : diam (cell t) ≤ H := by
    obtain ⟨y,hy⟩ := triangle_interior M t
    exact (M.maxDiameter_isGreatest ⟨y,M.interior_fit t hy⟩).2 (mem_range_self _)
  refine hd.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← integral_const_mul,← integral_const_mul]
  have hint : IntegrableOn (density M s (s.u-w.val) z) (cell t) := by
    rw [IntegrableOn,convex_restrictVolume_eq_interior (cell t) (convex_convexHull ℝ _)]
    exact (density_int M hΩ s _ z).mono_set (M.interior_fit t)
  apply integral_mono_ae (((hsquare_cont hw).continuousOn.integrableOn_compact hK).const_mul _)
    (hint.const_mul _)
  filter_upwards [he,hg,ae_restrict_mem hK.measurableSet] with x hx hy ht
  have h := density_bound M hb (hr x ht) hq
  unfold q at h
  rw [affine_hessian p s.smooth] at h
  unfold density
  rw [hx,hy]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ diam_nonneg hle 2)
    (hsquare_nn _ _)).trans h

end Assembly

end RitzPk.PlanarV5.Regular
