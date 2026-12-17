import RitzPk.Geometry.PhysicalSimilarity
import RitzPk.Completion.Geometry.HostChartTransport

/-!
# Literal translation and scalar dilation on ambient L2 fields

The map is x ↦ c + r x, with r > 0. The pull of an L2 class is the
actual inverse composition, and its squared norm is r^d times the
original squared norm. This file uses the protected arbitrary-integrand
similarity formula and Mathlib's integrability under nonzero dilation.
No arbitrary affine physical invariance is asserted. These lower maps
will transport the original H01 test closure and local free probes.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.SuppliedSimilarity
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical NNReal ENNReal Topology

variable {d : ℕ}

abbrev map (c : E d) (r : ℝ) : E d → E d :=
  similarityMap (LinearIsometryEquiv.refl ℝ (E d)) c r

abbrev inv (c : E d) (r : ℝ) : E d → E d :=
  similarityInv (LinearIsometryEquiv.refl ℝ (E d)) c r

abbrev homeomorph (c : E d) {r : ℝ} (hr : 0<r) : E d≃ₜE d :=
  similarityHomeomorph (LinearIsometryEquiv.refl ℝ (E d)) c hr.ne'

@[simp] theorem inv_map (c : E d) {r : ℝ} (hr : 0<r) (x : E d) :
    inv c r (map c r x)=x := similarityInv_map _ c hr.ne' x

@[simp] theorem map_inv (c : E d) {r : ℝ} (hr : 0<r) (x : E d) :
    map c r (inv c r x)=x := similarityMap_inv _ c hr.ne' x

theorem map_lipschitz (c : E d) (r : ℝ) : LipschitzWith ‖r‖₊ (map c r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (c + r • x) (c + r • y) ≤ _
  simp only [dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,norm_smul,coe_nnnorm, le_refl]

theorem inv_lipschitz (c : E d) (r : ℝ) : LipschitzWith ‖r⁻¹‖₊ (inv c r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (r⁻¹ • (x-c)) (r⁻¹ • (y-c)) ≤ _
  simp only [dist_eq_norm,← smul_sub,
    sub_sub_sub_cancel_right,norm_smul,coe_nnnorm, le_refl]

/-- Null sets are transported by the inverse map, rather than by an
unjustified assertion that a dilation preserves volume. -/
theorem ae_map (c : E d) {r : ℝ} (hr : 0<r)
    {P : E d → Prop} (hP : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, P (map c r x) := by
  have hN : volume {x : E d | ¬P x}=0 := ae_iff.mp hP
  have hi : volume (inv c r '' {x : E d | ¬P x})=0 :=
    Geometry.Host.lipschitzOn_image_null (inv_lipschitz c r).lipschitzOnWith hN
  apply ae_iff.mpr
  apply measure_mono_null _ hi
  intro x hx
  exact ⟨map c r x,hx,inv_map c hr x⟩

theorem ae_inv (c : E d) {r : ℝ} (hr : 0<r)
    {P : E d → Prop} (hP : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂volume, P (inv c r x) := by
  have hN : volume {x : E d | ¬P x}=0 := ae_iff.mp hP
  have hi : volume (map c r '' {x : E d | ¬P x})=0 :=
    Geometry.Host.lipschitzOn_image_null (map_lipschitz c r).lipschitzOnWith hN
  apply ae_iff.mpr
  apply measure_mono_null _ hi
  intro x hx
  exact ⟨inv c r x,hx,map_inv c hr x⟩

theorem integral_map (c : E d) {r : ℝ} (hr : 0<r) (f : E d → ℝ) :
    (∫ x:E d, f (map c r x))=(r^d)⁻¹*(∫ x:E d, f x) := by
  simpa only [map,similarityMap,E,
    finrank_euclideanSpace_fin] using!
    integral_facetSimilarity (LinearIsometryEquiv.refl ℝ (E d)) c hr.le f

theorem integral_inv (c : E d) {r : ℝ} (hr : 0<r) (f : E d → ℝ) :
    (∫ x:E d, f (inv c r x))=r^d*(∫ x:E d, f x) := by
  have he : inv c r=map (-r⁻¹ • c) r⁻¹ := by
    funext x
    change r⁻¹ • (x-c) = (-r⁻¹) • c + r⁻¹ • x
    rw [smul_sub, neg_smul]
    abel
  rw [he,integral_map _ (inv_pos.mpr hr),inv_pow,inv_inv]

section L2
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem memLp_inv (c : E d) {r : ℝ} (hr : 0<r)
    (f : Lp V 2 (volume : Measure (E d))) :
    MemLp (fun x => f (inv c r x)) 2 volume := by
  have hsm := (Lp.stronglyMeasurable f).comp_measurable
    (similarityInv_continuous (LinearIsometryEquiv.refl ℝ (E d)) c r).measurable
  apply (memLp_two_iff_integrable_sq_norm hsm.aestronglyMeasurable).mpr
  have hI := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hs := hI.comp_smul (inv_ne_zero hr.ne')
  have ht := (measurePreserving_add_right (volume : Measure (E d)) (-c)).integrable_comp_of_integrable hs
  simpa only [inv,similarityInv,
    sub_eq_add_neg,Function.comp_apply] using! ht

def pull (c : E d) {r : ℝ} (hr : 0<r)
    (f : Lp V 2 (volume : Measure (E d))) : Lp V 2 (volume : Measure (E d)) :=
  (memLp_inv c hr f).toLp (fun x => f (inv c r x))

theorem pull_ae (c : E d) {r : ℝ} (hr : 0<r)
    (f : Lp V 2 (volume : Measure (E d))) :
    pull c hr f =ᵐ[volume] fun x => f (inv c r x) :=
  MemLp.coeFn_toLp (memLp_inv c hr f)

private theorem norm_sq_Lp (f : Lp V 2 (volume : Measure (E d))) :
    ‖f‖^2 = ∫ x:E d, ‖f x‖^2 := by
  have hf := Lp.aestronglyMeasurable f
  rw [Lp.norm_def, toReal_eLpNorm hf, lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num) (by norm_num) hf]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg _))]

theorem pull_norm_sq (c : E d) {r : ℝ} (hr : 0<r)
    (f : Lp V 2 (volume : Measure (E d))) : ‖pull c hr f‖^2=r^d*‖f‖^2 := by
  rw [norm_sq_Lp, norm_sq_Lp]
  calc
    _ = ∫ x:E d, ‖f (inv c r x)‖^2 := integral_congr_ae
      ((pull_ae c hr f).mono (fun _ hx => by rw [hx]))
    _ = _ := integral_inv c hr (fun x => ‖f x‖^2)

def pullLinear (c : E d) {r : ℝ} (hr : 0<r) :
    Lp V 2 (volume : Measure (E d)) →ₗ[ℝ] Lp V 2 (volume : Measure (E d)) where
  toFun := pull c hr
  map_add' f g := by
    apply Lp.ext
    filter_upwards [pull_ae c hr (f+g),pull_ae c hr f,pull_ae c hr g,
      ae_inv c hr (Lp.coeFn_add f g),Lp.coeFn_add (pull c hr f) (pull c hr g)]
      with x hsum hf hg hfg hout
    rw [hsum,hfg,hout,Pi.add_apply,Pi.add_apply,hf,hg]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [pull_ae c hr (a • f),pull_ae c hr f,
      ae_inv c hr (Lp.coeFn_smul a f),Lp.coeFn_smul a (pull c hr f)]
      with x hsum hf hsf hout
    rw [hsum,hsf,RingHom.id_apply,hout,Pi.smul_apply,Pi.smul_apply,hf]

/-- Continuity is proved in the genuine L2 norm; there is no implicit
normalization of a Sobolev seminorm. -/
def pullL (c : E d) {r : ℝ} (hr : 0<r) :
    Lp V 2 (volume : Measure (E d)) →L[ℝ] Lp V 2 (volume : Measure (E d)) :=
  (pullLinear c hr).mkContinuous (Real.sqrt (r^d)) (by
    intro f
    change ‖pull c hr f‖≤Real.sqrt (r^d)*‖f‖
    have hs := pull_norm_sq c hr f
    have hroot := Real.sq_sqrt (pow_nonneg hr.le d)
    have hnon : 0≤Real.sqrt (r^d)*‖f‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [sq_nonneg (‖pull c hr f‖-Real.sqrt (r^d)*‖f‖)])

end L2

end RitzPk.Completion.SuppliedSimilarity
