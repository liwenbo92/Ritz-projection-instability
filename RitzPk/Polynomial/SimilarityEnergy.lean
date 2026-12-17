import RitzPk.Polynomial.PhysicalGradient
import RitzMain.Realization.LocalFacetSimilarity

/-!
Actual inverse-similarity transport of arbitrary polynomial fields.

The chain rule is proved for general differentiable scalar functions and
the mixed energy identity for general C1 functions on compact measurable
cells. The change of variables is the trusted arbitrary-integrand theorem
`integral_facetSimilarity_on`; no constant-gradient P1 cell identity is
used. The isometry may reverse orientation: Euclidean volume, not a signed
Jacobian, supplies the factor r^d.

This file does not assert a general H01 transport equivalence. Its final
weak-gradient theorem identifies the gradient of an actual H01 member
once its actual transported representative is known.

Source-written continuation; not kernel checked in this environment.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped ENNReal ContDiff

variable {d : ℕ}

def similarityMap (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) (r : ℝ) (x : E d) : E d :=
  c + r • e x

def similarityInv (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) (r : ℝ) (x : E d) : E d :=
  e.symm (r⁻¹ • (x-c))

def similarityTransport (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) (r : ℝ)
    (f : E d → ℝ) : E d → ℝ := fun x => f (similarityInv e c r x)

@[simp] theorem similarityInv_map (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : r ≠ 0) (x : E d) :
    similarityInv e c r (similarityMap e c r x) = x := by
  simp only [similarityInv, similarityMap, add_sub_cancel_left, smul_smul,
    inv_mul_cancel₀ hr, one_smul, e.symm_apply_apply]

@[simp] theorem similarityMap_inv (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : r ≠ 0) (x : E d) :
    similarityMap e c r (similarityInv e c r x) = x := by
  simp only [similarityInv, similarityMap, e.apply_symm_apply, smul_smul,
    mul_inv_cancel₀ hr, one_smul]
  abel

theorem similarityMap_continuous (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) (r : ℝ) :
    Continuous (similarityMap e c r) :=
  continuous_const.add (e.continuous.const_smul r)

theorem similarityInv_continuous (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) (r : ℝ) :
    Continuous (similarityInv e c r) :=
  e.symm.continuous.comp ((continuous_id.sub continuous_const).const_smul r⁻¹)

def similarityHomeomorph (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : r ≠ 0) : E d ≃ₜ E d where
  toFun := similarityMap e c r
  invFun := similarityInv e c r
  left_inv := similarityInv_map e c hr
  right_inv := similarityMap_inv e c hr
  continuous_toFun := similarityMap_continuous e c r
  continuous_invFun := similarityInv_continuous e c r

theorem similarityInv_mem_image (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : r ≠ 0) {S : Set (E d)} {x : E d} :
    x ∈ similarityMap e c r '' S ↔ similarityInv e c r x ∈ S := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [similarityInv_map e c hr] using hy
  · intro hx
    exact ⟨similarityInv e c r x,hx,similarityMap_inv e c hr x⟩

def similarityAffine (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) (r : ℝ) :
    E d →ᵃ[ℝ] E d :=
  AffineMap.const ℝ _ c + (r • e.toLinearEquiv.toLinearMap).toAffineMap

@[simp] theorem similarityAffine_apply (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    (r : ℝ) (x : E d) : similarityAffine e c r x = similarityMap e c r x := rfl

def similarityInvAffine (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) (r : ℝ) :
    E d →ᵃ[ℝ] E d where
  toFun := similarityInv e c r
  linear := r⁻¹ • e.symm.toLinearEquiv.toLinearMap
  map_vadd' x v := by
    simp only [similarityInv, vadd_eq_add, add_sub_assoc, smul_add, map_add,
      map_smul, LinearMap.smul_apply]
    rfl

@[simp] theorem similarityInvAffine_apply (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    (r : ℝ) (x : E d) : similarityInvAffine e c r x = similarityInv e c r x := rfl

theorem totalDegree_similarityTransport {k : ℕ} (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) (r : ℝ) {f : E d → ℝ} (hf : f ∈ totalDegreeSpace d k) :
    similarityTransport e c r f ∈ totalDegreeSpace d k :=
  totalDegree_comp_affine hf (similarityInvAffine e c r)

theorem totalDegree_similarityMap {k : ℕ} (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) (r : ℝ) {f : E d → ℝ} (hf : f ∈ totalDegreeSpace d k) :
    (fun x => f (similarityMap e c r x)) ∈ totalDegreeSpace d k :=
  totalDegree_comp_affine hf (similarityAffine e c r)

/-- All polynomial modes are retained in both directions. -/
def similarityPolynomialEquiv (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    {r : ℝ} (hr : r ≠ 0) (k : ℕ) :
    totalDegreeSpace d k ≃ₗ[ℝ] totalDegreeSpace d k where
  toFun f := ⟨similarityTransport e c r f.val,totalDegree_similarityTransport e c r f.property⟩
  invFun f := ⟨fun x => f.val (similarityMap e c r x),totalDegree_similarityMap e c r f.property⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    exact congrArg f.val (similarityInv_map e c hr x)
  right_inv f := by
    apply Subtype.ext
    funext x
    exact congrArg f.val (similarityMap_inv e c hr x)
  map_add' f g := by apply Subtype.ext; rfl
  map_smul' a f := by apply Subtype.ext; rfl

theorem similarityInv_hasFDerivAt (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) (r : ℝ) (x : E d) :
    HasFDerivAt (similarityInv e c r) (r⁻¹ • (e.symm : E d →L[ℝ] E d)) x := by
  let L : E d →L[ℝ] E d := r⁻¹ • (e.symm : E d →L[ℝ] E d)
  have hfun : similarityInv e c r = fun y => L y-L c := by
    funext y
    simp only [similarityInv, L, ContinuousLinearMap.smul_apply, map_smul,
      map_sub, smul_sub]
    rfl
  rw [hfun]
  exact L.hasFDerivAt.sub_const (L c)

theorem similarityInv_contDiff (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) (r : ℝ) : ContDiff ℝ ∞ (similarityInv e c r) := by
  let L : E d →L[ℝ] E d := r⁻¹ • (e.symm : E d →L[ℝ] E d)
  have hfun : similarityInv e c r = fun y => L y-L c := by
    funext y
    simp only [similarityInv, L, ContinuousLinearMap.smul_apply, map_smul,
      map_sub, smul_sub]
    rfl
  rw [hfun]
  exact L.contDiff.sub contDiff_const

theorem similarityTransport_contDiff (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) (r : ℝ) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (similarityTransport e c r f) :=
  hf.comp (similarityInv_contDiff e c r)

theorem similarityTransport_contDiff_one (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) (r : ℝ) {f : E d → ℝ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (similarityTransport e c r f) :=
  hf.comp ((similarityInv_contDiff e c r).of_le (by simp))

theorem similarityTransport_hasFDerivAt (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) (r : ℝ) {f : E d → ℝ} (x : E d)
    (hf : DifferentiableAt ℝ f (similarityInv e c r x)) :
    HasFDerivAt (similarityTransport e c r f)
      ((fderiv ℝ f (similarityInv e c r x)).comp
        (r⁻¹ • (e.symm : E d →L[ℝ] E d))) x :=
  hf.hasFDerivAt.comp x (similarityInv_hasFDerivAt e c r x)

/-- The actual Euclidean Riesz gradient, including its rotation. -/
theorem similarityTransport_gradient (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) (r : ℝ) {f : E d → ℝ} (x : E d)
    (hf : DifferentiableAt ℝ f (similarityInv e c r x)) :
    gradient (similarityTransport e c r f) x =
      r⁻¹ • e (gradient f (similarityInv e c r x)) := by
  have hchain := (similarityTransport_hasFDerivAt e c r x hf).fderiv
  apply ext_inner_right ℝ
  intro v
  have he : inner ℝ (e (gradient f (similarityInv e c r x))) v =
      inner ℝ (gradient f (similarityInv e c r x)) (e.symm v) := by
    simpa only [e.apply_symm_apply] using
      e.inner_map_map (gradient f (similarityInv e c r x)) (e.symm v)
  rw [inner_gradient_left, hchain, real_inner_smul_left, he, inner_gradient_left]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    map_smul, smul_eq_mul]
  rfl

theorem similarityTransport_gradient_at_map (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) {r : ℝ} (hr : r ≠ 0) {f : E d → ℝ}
    (hf : Differentiable ℝ f) (x : E d) :
    gradient (similarityTransport e c r f) (similarityMap e c r x) =
      r⁻¹ • e (gradient f x) := by
  rw [similarityTransport_gradient e c r _ (hf _), similarityInv_map e c hr]

theorem similarityTransport_gradient_norm (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) {r : ℝ} (hr : 0 < r) {f : E d → ℝ}
    (hf : Differentiable ℝ f) (x : E d) :
    ‖gradient (similarityTransport e c r f) x‖ =
      r⁻¹ * ‖gradient f (similarityInv e c r x)‖ := by
  rw [similarityTransport_gradient e c r x (hf _), norm_smul, e.norm_map,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]

theorem similarityTransport_inner_at_map (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) {r : ℝ} (hr : r ≠ 0) {f g : E d → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : E d) :
    inner ℝ (gradient (similarityTransport e c r f) (similarityMap e c r x))
      (gradient (similarityTransport e c r g) (similarityMap e c r x)) =
      (r⁻¹*r⁻¹) * inner ℝ (gradient f x) (gradient g x) := by
  rw [similarityTransport_gradient_at_map e c hr hf,
    similarityTransport_gradient_at_map e c hr hg,
    real_inner_smul_left, real_inner_smul_right, e.inner_map_map]
  ring

/-- This is a scalar power identity, not a constant-gradient cell theorem. -/
theorem similarityEnergy_power (hd : 2 ≤ d) (r : ℝ) (hr : r ≠ 0) :
    r^d * (r⁻¹*r⁻¹) = r^(d-2) := by
  calc
    r^d * (r⁻¹*r⁻¹) = (r^(d-2)*r^2)*(r⁻¹*r⁻¹) := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    _ = r^(d-2) := by field_simp [hr]

def physicalCellEnergy (S : Set (E d)) (f g : E d → ℝ) : ℝ :=
  ∫ x in S, inner ℝ (gradient f x) (gradient g x)

/-- Full mixed cell energy for arbitrary C1 fields. Compactness supplies
the genuine measurable cells used by the trusted change of variables. -/
theorem similarityTransport_cell_energy (hd : 2 ≤ d)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : 0 < r)
    {S : Set (E d)} (hS : IsCompact S) {f g : E d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    physicalCellEnergy (similarityMap e c r '' S)
      (similarityTransport e c r f) (similarityTransport e c r g) =
      r^(d-2) * physicalCellEnergy S f g := by
  let h : E d → ℝ := fun x => inner ℝ
    (gradient (similarityTransport e c r f) x)
    (gradient (similarityTransport e c r g) x)
  have hcv : (∫ y in S, h (similarityMap e c r y)) =
      (r^d)⁻¹ * ∫ x in similarityMap e c r '' S, h x := by
    simpa only [similarityMap, map_smul, finrank_euclideanSpace_fin] using
      integral_facetSimilarity_on e c hr hS h
  have hint : (∫ y in S, h (similarityMap e c r y)) =
      (r⁻¹*r⁻¹) * physicalCellEnergy S f g := by
    dsimp only [h]
    simp_rw [similarityTransport_inner_at_map e c hr.ne'
      (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
    exact integral_const_mul _ _
  change (∫ x in similarityMap e c r '' S, h x) = _
  calc
    (∫ x in similarityMap e c r '' S, h x) =
        r^d * (∫ y in S, h (similarityMap e c r y)) := by
      rw [hcv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
    _ = r^d * ((r⁻¹*r⁻¹) * physicalCellEnergy S f g) := by rw [hint]
    _ = r^(d-2) * physicalCellEnergy S f g := by
      rw [← mul_assoc, similarityEnergy_power hd r hr.ne']

theorem polynomial_similarity_cell_energy (hd : 2 ≤ d)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : 0 < r)
    {S : Set (E d)} (hS : IsCompact S) {k l : ℕ} {f g : E d → ℝ}
    (hf : f ∈ totalDegreeSpace d k) (hg : g ∈ totalDegreeSpace d l) :
    physicalCellEnergy (similarityMap e c r '' S)
      (similarityTransport e c r f) (similarityTransport e c r g) =
      r^(d-2) * physicalCellEnergy S f g :=
  similarityTransport_cell_energy hd e c hr hS
    ((totalDegree_contDiff hf).of_le (by simp))
    ((totalDegree_contDiff hg).of_le (by simp))

theorem polynomial_similarity_cell_integrable (e : E d ≃ₗᵢ[ℝ] E d)
    (c : E d) (r : ℝ) {S : Set (E d)} (hS : IsCompact S)
    {k l : ℕ} {f g : E d → ℝ}
    (hf : f ∈ totalDegreeSpace d k) (hg : g ∈ totalDegreeSpace d l) :
    IntegrableOn (fun x => inner ℝ (gradient f x) (gradient g x)) S ∧
    IntegrableOn (fun x => inner ℝ (gradient (similarityTransport e c r f) x)
      (gradient (similarityTransport e c r g) x)) (similarityMap e c r '' S) := by
  exact ⟨((polynomialGradient_continuous hf).inner
      (polynomialGradient_continuous hg)).continuousOn.integrableOn_compact hS,
    ((polynomialGradient_continuous (totalDegree_similarityTransport e c r hf)).inner
      (polynomialGradient_continuous (totalDegree_similarityTransport e c r hg))).continuousOn.integrableOn_compact
        (hS.image (similarityMap_continuous e c r))⟩

/-- The same mixed formula on whole-space Lebesgue integrals. -/
theorem similarityTransport_integral_energy (hd : 2 ≤ d)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : 0 < r)
    {f g : E d → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    (∫ x : E d, inner ℝ (gradient (similarityTransport e c r f) x)
      (gradient (similarityTransport e c r g) x)) =
      r^(d-2) * ∫ x : E d, inner ℝ (gradient f x) (gradient g x) := by
  let h : E d → ℝ := fun x => inner ℝ
    (gradient (similarityTransport e c r f) x)
    (gradient (similarityTransport e c r g) x)
  have hcv : (∫ y : E d, h (similarityMap e c r y)) =
      (r^d)⁻¹ * ∫ x : E d, h x := by
    simpa only [similarityMap, map_smul, finrank_euclideanSpace_fin] using
      integral_facetSimilarity e c hr.le h
  have hint : (∫ y : E d, h (similarityMap e c r y)) =
      (r⁻¹*r⁻¹) * ∫ x : E d, inner ℝ (gradient f x) (gradient g x) := by
    dsimp only [h]
    simp_rw [similarityTransport_inner_at_map e c hr.ne'
      (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num))]
    exact integral_const_mul _ _
  calc
    (∫ x : E d, h x) = r^d * (∫ y : E d, h (similarityMap e c r y)) := by
      rw [hcv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
    _ = r^d * ((r⁻¹*r⁻¹) * ∫ x : E d, inner ℝ (gradient f x) (gradient g x)) := by rw [hint]
    _ = r^(d-2) * ∫ x : E d, inner ℝ (gradient f x) (gradient g x) := by
      rw [← mul_assoc, similarityEnergy_power hd r hr.ne']

theorem physicalGradient_smul {f : E d → ℝ} (hf : Differentiable ℝ f)
    (a : ℝ) (x : E d) : gradient (a • f) x = a • gradient f x := by
  unfold gradient
  change (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ (fun y => a*f y) x) = _
  rw [((hf x).hasFDerivAt.const_mul a).fderiv, map_smul]

theorem physicalCellEnergy_smul_left (S : Set (E d)) {f : E d → ℝ}
    (hf : Differentiable ℝ f) (g : E d → ℝ) (a : ℝ) :
    physicalCellEnergy S (a • f) g = a * physicalCellEnergy S f g := by
  unfold physicalCellEnergy
  simp_rw [physicalGradient_smul hf, real_inner_smul_left]
  exact integral_const_mul _ _

theorem physicalCellEnergy_smul_right (S : Set (E d)) (f : E d → ℝ)
    {g : E d → ℝ} (hg : Differentiable ℝ g) (a : ℝ) :
    physicalCellEnergy S f (a • g) = a * physicalCellEnergy S f g := by
  unfold physicalCellEnergy
  simp_rw [physicalGradient_smul hg, real_inner_smul_right]
  exact integral_const_mul _ _

/-- r^(2-d) is represented by the inverse of r^(d-2), with d>=2 at
energy consumers. Natural subtraction is never used for 2-d. -/
def similarityCompensatedDual (e : E d ≃ₗᵢ[ℝ] E d) (c : E d)
    (r : ℝ) (z : E d → ℝ) : E d → ℝ :=
  (r^(d-2))⁻¹ • similarityTransport e c r z

theorem similarityTransport_compensated_pairing (hd : 2 ≤ d)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : 0 < r)
    {S : Set (E d)} (hS : IsCompact S) {f z : E d → ℝ}
    (hf : ContDiff ℝ 1 f) (hz : ContDiff ℝ 1 z) :
    physicalCellEnergy (similarityMap e c r '' S)
      (similarityTransport e c r f) (similarityCompensatedDual e c r z) =
      physicalCellEnergy S f z := by
  unfold similarityCompensatedDual
  rw [physicalCellEnergy_smul_right _ _
    ((similarityTransport_contDiff_one e c r hz).differentiable (by norm_num)),
    similarityTransport_cell_energy hd e c hr hS hf hz, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

theorem similarityCompensatedDual_cell_energy (hd : 2 ≤ d)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : 0 < r)
    {S : Set (E d)} (hS : IsCompact S) {z : E d → ℝ}
    (hz : ContDiff ℝ 1 z) :
    physicalCellEnergy (similarityMap e c r '' S)
      (similarityCompensatedDual e c r z) (similarityCompensatedDual e c r z) =
      (r^(d-2))⁻¹ * physicalCellEnergy S z z := by
  unfold similarityCompensatedDual
  have hdiff := (similarityTransport_contDiff_one e c r hz).differentiable (by norm_num)
  rw [physicalCellEnergy_smul_left _ hdiff,
    physicalCellEnergy_smul_right _ _ hdiff,
    similarityTransport_cell_energy hd e c hr hS hz hz]
  field_simp [pow_ne_zero (d-2) hr.ne']

/-- Actual weak-gradient identification after membership and the actual
representative have been supplied; membership itself is not assumed as
an automatic consequence of a coefficient-space transport. -/
theorem H01_gradient_similarityTransport_ae_on
    (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω)
    {U : Set (E d)} (hU : IsOpen U)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) (r : ℝ)
    {f : E d → ℝ} (hf : ContDiff ℝ 1 f)
    (hvalue : H01_value Ω u =ᵐ[volume.restrict U] similarityTransport e c r f) :
    H01_gradient Ω u =ᵐ[volume.restrict U]
      (fun x => r⁻¹ • e (gradient f (similarityInv e c r x))) := by
  have h := weakGradient_eq_smoothGradient_ae_on u.val
    (H01_hasWeakGradientL2 Ω u.property) hU (similarityTransport e c r f)
    (similarityTransport_contDiff_one e c r hf) hvalue
  filter_upwards [h] with x hx
  exact hx.trans (similarityTransport_gradient e c r x (hf.differentiable (by norm_num) _))

end RitzPk
