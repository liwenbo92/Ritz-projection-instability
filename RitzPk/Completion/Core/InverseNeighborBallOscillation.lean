import RitzPk.Completion.Geometry.InverseNeighborBallChain
import RitzPk.Completion.Core.InverseNeighborRepresentative

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open CoordinateNecessity Geometry.Host
open scoped Classical NNReal ENNReal Topology

variable {d : ℕ}

def scalePoint (z : E d) (h : ℝ) (ξ : E d) : E d := z+h • ξ

theorem scalePoint_dist (z : E d) {h : ℝ} (hh : 0<h) (x y : E d) :
    dist (scalePoint z h x) (scalePoint z h y)=h*dist x y := by
  have he : scalePoint z h x-scalePoint z h y=h • (x-y) := by
    simp only [scalePoint,smul_sub]
    abel
  rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos hh,dist_eq_norm]

@[simp] theorem scalePoint_normalizePoint (z : E d) {h : ℝ} (hh : 0<h) (x : E d) :
    scalePoint z h (normalizePoint z h x)=x := by
  simp only [scalePoint,normalizePoint,smul_smul,mul_inv_cancel₀ hh.ne',one_smul]
  abel

@[simp] theorem normalizePoint_scalePoint (z : E d) {h : ℝ} (hh : 0<h) (x : E d) :
    normalizePoint z h (scalePoint z h x)=x := by
  simp only [scalePoint,normalizePoint,add_sub_cancel_left,smul_smul,
    inv_mul_cancel₀ hh.ne',one_smul]

theorem scalePoint_hasFDerivAt (z : E d) (h : ℝ) (x : E d) :
    HasFDerivAt (scalePoint z h) (h • ContinuousLinearMap.id ℝ (E d)) x :=
  ((hasFDerivAt_id x).const_smul h).const_add z

theorem scalePoint_ae (z : E d) {h : ℝ} (hh : 0<h)
    {P : E d → Prop} (hP : ∀ᵐ x ∂volume,P x) :
    ∀ᵐ ξ ∂volume,P (scalePoint z h ξ) := by
  let N := {x : E d | ¬ P x}
  have hN : volume N=0 := by simpa only [N] using ae_iff.mp hP
  have hν : LipschitzWith (Real.toNNReal h⁻¹) (normalizePoint z h) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [normalizePoint_dist z hh,Real.coe_toNNReal _ (inv_pos.mpr hh).le]
    exact le_of_eq (by ring)
  have hnull : volume (normalizePoint z h '' N)=0 :=
    lipschitzOn_image_null hν.lipschitzOnWith hN
  apply ae_iff.mpr
  apply measure_mono_null _ hnull
  intro ξ hξ
  exact ⟨scalePoint z h ξ,hξ,normalizePoint_scalePoint z hh ξ⟩

theorem scalePoint_image_closedBall (z : E d) {h ρ : ℝ} (hh : 0<h) :
    scalePoint z h '' closedBall (0:E d) ρ=closedBall z (ρ*h) := by
  ext x
  constructor
  · rintro ⟨ξ,hξ,rfl⟩
    have he : scalePoint z h (0:E d)=z := by simp only [scalePoint,smul_zero,add_zero]
    rw [mem_closedBall]
    nth_rw 2 [← he]
    rw [scalePoint_dist z hh]
    exact (mul_le_mul_of_nonneg_left hξ hh.le).trans_eq (mul_comm _ _)
  · intro hx
    refine ⟨normalizePoint z h x,?_,scalePoint_normalizePoint z hh x⟩
    have he : normalizePoint z h z=0 := by simp only [normalizePoint,sub_self,smul_zero]
    rw [mem_closedBall,← he,normalizePoint_dist z hh]
    exact (div_le_iff₀ hh).mpr hx

/-- The exact affine Jacobian on the entire closed physical ball. -/
theorem scalePoint_integral_closedBall (z : E d) {h ρ : ℝ} (hh : 0<h)
    (f : E d → ℝ) :
    (∫ x in closedBall z (ρ*h),f x)=h^d*
      (∫ ξ in closedBall (0:E d) ρ,f (scalePoint z h ξ)) := by
  have hinj : Function.Injective (scalePoint z h) := by
    intro x y he
    have hn := congrArg (normalizePoint z h) he
    simpa only [normalizePoint_scalePoint z hh] using hn
  have hdet : |(h • ContinuousLinearMap.id ℝ (E d)).det|=h^d := by
    change |(h • (LinearMap.id : E d →ₗ[ℝ] E d)).det|=h^d
    rw [LinearMap.det_smul,LinearMap.det_id,finrank_euclideanSpace_fin,mul_one,
      abs_of_pos (pow_pos hh d)]
  rw [← scalePoint_image_closedBall z hh]
  calc
    _=∫ ξ in closedBall (0:E d) ρ,
        |(h • ContinuousLinearMap.id ℝ (E d)).det| • f (scalePoint z h ξ) :=
      integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
        (fun ξ _ => (scalePoint_hasFDerivAt z h ξ).hasFDerivWithinAt) hinj.injOn f
    _=_ := by simp only [hdet,smul_eq_mul]; exact integral_const_mul _ _

/-- A scalar extension is normalized by the exact physical length
and amplitude.  No chart-dependent factor survives this identity. -/
theorem normalized_ball_energy
    {f : E d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (z : E d) {h m ρ : ℝ} (hh : 0<h) (hm : 0< m) :
    (∫ ξ in closedBall (0:E d) ρ,
      ‖fderiv ℝ (fun η => (h*m)⁻¹ • f (scalePoint z h η)) ξ‖^2)=
      (∫ x in closedBall z (ρ*h),‖fderiv ℝ f x‖^2)/(m^2*h^d) := by
  have hder : ∀ᵐ ξ ∂volume,
      fderiv ℝ (fun η => (h*m)⁻¹ • f (scalePoint z h η)) ξ=
        m⁻¹ • fderiv ℝ f (scalePoint z h ξ) := by
    filter_upwards [scalePoint_ae z hh (hf.ae_differentiableAt (μ := volume))] with ξ hξ
    have hc := (hξ.hasFDerivAt.comp ξ (scalePoint_hasFDerivAt z h ξ)).const_smul (h*m)⁻¹
    erw [hc.fderiv,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id,smul_smul]
    congr 1
    field_simp [hh.ne',hm.ne']
  have he : (∫ ξ in closedBall (0:E d) ρ,‖fderiv ℝ f (scalePoint z h ξ)‖^2)=
      (∫ x in closedBall z (ρ*h),‖fderiv ℝ f x‖^2)/h^d := by
    apply (eq_div_iff (pow_ne_zero _ hh.ne')).mpr
    rw [scalePoint_integral_closedBall z hh]
    ring
  calc
    _=∫ ξ in closedBall (0:E d) ρ,m⁻¹^2*‖fderiv ℝ f (scalePoint z h ξ)‖^2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hder] with ξ hξ
      rw [hξ,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hm),mul_pow]
    _=m⁻¹^2*(∫ ξ in closedBall (0:E d) ρ,‖fderiv ℝ f (scalePoint z h ξ)‖^2) :=
      integral_const_mul _ _
    _=_ := by rw [he]; field_simp [hh.ne',hm.ne'] <;> ring

/-- Structural constants precede every center, length, amplitude,
residual and physical evaluation point. -/
theorem exists_scaled_ball_oscillation
    (ρ : ℝ) (hρ : 0<ρ) (L : ℝ≥0) (ε : ℝ) (hε : 0<ε) :
    ∃ A : ℝ,1≤A ∧ ∀ (z : E d) (h m : ℝ),0<h → 0< m →
      ∀ f : E d → ℝ,
      LipschitzOnWith (L*Real.toNNReal m) f (closedBall z (ρ*h)) →
      ∀ x∈closedBall z (ρ*h),∀ y∈closedBall z (ρ*h),
        |f x-f y|≤h*m*(ε+A*
          ((∫ w in closedBall z (ρ*h),‖fderiv ℝ f w‖^2)/(m^2*h^d))) := by
  have hne : (interior (closedBall (0:E d) ρ)).Nonempty := by
    refine ⟨0,mem_interior_iff_mem_nhds.mpr ?_⟩
    exact Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hρ)) ball_subset_closedBall
  obtain ⟨A,hA,hfixed⟩ := exists_lipschitz_oscillation_energy_control
    (closedBall (0:E d) ρ) (isCompact_closedBall _ _) (convex_closedBall _ _) hne L ε hε
  refine ⟨A,hA,?_⟩
  intro z h m hh hm f hf x hx y hy
  obtain ⟨g,hg,he⟩ := hf.extend_real
  let F : E d → ℝ := fun ξ => (h*m)⁻¹ • g (scalePoint z h ξ)
  have hF : LipschitzWith L F := by
    apply LipschitzWith.of_dist_le_mul
    intro ξ η
    calc
      _=(h*m)⁻¹*dist (g (scalePoint z h ξ)) (g (scalePoint z h η)) := by
        simp only [F,dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (mul_pos hh hm))]
      _≤(h*m)⁻¹*((L:ℝ)*m*dist (scalePoint z h ξ) (scalePoint z h η)) := by
        apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (mul_pos hh hm)).le
        simpa only [NNReal.coe_mul,Real.coe_toNNReal _ hm.le] using hg.dist_le_mul _ _
      _=(L:ℝ)*dist ξ η := by
        rw [scalePoint_dist z hh]
        field_simp [hh.ne',hm.ne']
  have hξ : normalizePoint z h x∈closedBall (0:E d) ρ := by
    have hi := (scalePoint_image_closedBall z hh).symm ▸ hx
    obtain ⟨ξ,hξ,heξ⟩ := hi
    simpa only [← heξ,normalizePoint_scalePoint z hh] using hξ
  have hη : normalizePoint z h y∈closedBall (0:E d) ρ := by
    have hi := (scalePoint_image_closedBall z hh).symm ▸ hy
    obtain ⟨η,hη,heη⟩ := hi
    simpa only [← heη,normalizePoint_scalePoint z hh] using hη
  have hbound := hfixed F hF _ hξ _ hη
  have henergy : (∫ w in closedBall z (ρ*h),‖fderiv ℝ g w‖^2)=
      ∫ w in closedBall z (ρ*h),‖fderiv ℝ f w‖^2 := by
    apply integral_congr_ae
    filter_upwards [derivative_ae_eq_of_eqOn_convex (convex_closedBall _ _) he] with w hw
    rw [hw]
  rw [show (∫ ξ in closedBall (0:E d) ρ,‖fderiv ℝ F ξ‖^2)=_
    from normalized_ball_energy hg z hh hm,henergy] at hbound
  have hvalue : |F (normalizePoint z h x)-F (normalizePoint z h y)|=
      |f x-f y|/(h*m) := by
    simp only [F,scalePoint_normalizePoint z hh,← he hx,← he hy,smul_eq_mul,
      ← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (mul_pos hh hm))]
    ring
  rw [hvalue] at hbound
  exact (div_le_iff₀ (mul_pos hh hm)).mp hbound |>.trans_eq (mul_comm _ _)

/-- The inverse-polynomial normalization uses m=1+q.  Only the
actual physical-ball energy is bounded here, with its true h^d scale. -/
theorem exists_scaled_ball_residual_oscillation
    (ρ : ℝ) (hρ : 0<ρ) (L : ℝ≥0) (ε : ℝ) (hε : 0<ε) :
    ∃ A : ℝ,1≤A ∧ ∀ (z : E d) (h q : ℝ),0<h → 0≤q →
      ∀ f : E d → ℝ,
      LipschitzOnWith (L*Real.toNNReal (1+q)) f (closedBall z (ρ*h)) →
      (∫ w in closedBall z (ρ*h),‖fderiv ℝ f w‖^2)≤h^d*q^2 →
      ∀ x∈closedBall z (ρ*h),∀ y∈closedBall z (ρ*h),
        |f x-f y|≤h*(ε+(ε+A)*q) := by
  obtain ⟨A,hA,hball⟩ := exists_scaled_ball_oscillation ρ hρ L ε hε
  refine ⟨A,hA,?_⟩
  intro z h q hh hq f hf henergy x hx y hy
  have hm : 0<1+q := by linarith
  have hp : 0<h^d := pow_pos hh d
  have hden : 0<(1+q)^2*h^d := mul_pos (sq_pos_of_pos hm) hp
  have he : (∫ w in closedBall z (ρ*h),‖fderiv ℝ f w‖^2)/((1+q)^2*h^d)
      ≤q^2/(1+q)^2 := by
    apply (div_le_iff₀ hden).mpr
    exact henergy.trans_eq (by field_simp [hm.ne',hp.ne'] <;> ring)
  have hfrac : q^2/(1+q)≤q := (div_le_iff₀ hm).mpr (by nlinarith)
  calc
    _≤h*(1+q)*(ε+A*((∫ w in closedBall z (ρ*h),‖fderiv ℝ f w‖^2)/
        ((1+q)^2*h^d))) := hball z h (1+q) hh hm f hf x hx y hy
    _≤h*(1+q)*(ε+A*(q^2/(1+q)^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left he (zero_le_one.trans hA))) (mul_nonneg hh.le hm.le)
    _=h*(ε*(1+q)+A*(q^2/(1+q))) := by field_simp [hm.ne'] <;> ring
    _≤h*(ε*(1+q)+A*q) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfrac (zero_le_one.trans hA))) hh.le
    _=h*(ε+(ε+A)*q) := by ring

end RitzPk.Completion.InverseNeighbor
