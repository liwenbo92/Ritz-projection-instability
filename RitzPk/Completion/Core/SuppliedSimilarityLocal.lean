import RitzPk.Completion.Core.SuppliedSimilarityH01
import RitzPk.Completion.Geometry.HostProbeRestriction

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.SuppliedSimilarity
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical ENNReal Distributions

variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

theorem reverse_inv (c : E d) {r : ℝ} (hr : 0<r) (x : E d) :
    inv (-r⁻¹ • c) r⁻¹ x=map c r x := by
  change (r⁻¹)⁻¹ • (x - (-r⁻¹) • c) = c + r • x
  rw [inv_inv, neg_smul, sub_neg_eq_add, smul_add, smul_inv_smul₀ hr.ne', add_comm]

theorem ae_map_restrict (c : E d) {r : ℝ} (hr : 0<r)
    {S U : Set (E d)} (hS : MeasurableSet S) (hU : MeasurableSet U)
    (hmap : MapsTo (map c r) S U) {P : E d → Prop}
    (hP : ∀ᵐ y ∂volume.restrict U, P y) :
    ∀ᵐ x ∂volume.restrict S, P (map c r x) := by
  have h := ae_map c hr ((ae_restrict_iff' hU).mp hP)
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem hS] with x hx hxS
  exact hx (hmap hxS)

theorem ae_inv_restrict (c : E d) {r : ℝ} (hr : 0<r)
    {S U : Set (E d)} (hS : MeasurableSet S) (hU : MeasurableSet U)
    (hinv : MapsTo (inv c r) S U) {P : E d → Prop}
    (hP : ∀ᵐ y ∂volume.restrict U, P y) :
    ∀ᵐ x ∂volume.restrict S, P (inv c r x) := by
  have h := ae_inv c hr ((ae_restrict_iff' hU).mp hP)
  filter_upwards [ae_restrict_of_ae h,ae_restrict_mem hS] with x hx hxS
  exact hx (hinv hxS)

section Fields
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def backField (c : E d) {r : ℝ} (hr : 0<r)
    (D Ω : TopologicalSpace.Opens (E d))
    (v : Lp V 2 (volume.restrict (Ω:Set (E d)))) :
    Lp V 2 (volume.restrict (D:Set (E d))) :=
  restrictL2 (D:Set (E d))
    (pull (-r⁻¹ • c) (inv_pos.mpr hr)
      (zeroExtendL2 (Ω:Set (E d)) Ω.isOpen.measurableSet v))

theorem backField_zeroExtension_ae (c : E d) {r : ℝ} (hr : 0<r)
    (D Ω : TopologicalSpace.Opens (E d))
    (v : Lp V 2 (volume.restrict (Ω:Set (E d)))) :
    backField c hr D Ω v =ᵐ[volume.restrict (D:Set (E d))]
      fun x => zeroExtendL2 (Ω:Set (E d)) Ω.isOpen.measurableSet v (map c r x) := by
  let z := zeroExtendL2 (Ω:Set (E d)) Ω.isOpen.measurableSet v
  filter_upwards [restrictL2_coeFn (D:Set (E d))
      (pull (-r⁻¹ • c) (inv_pos.mpr hr) z),
    ae_restrict_of_ae (pull_ae (-r⁻¹ • c) (inv_pos.mpr hr) z)] with x hl hp
  change restrictL2 _ _ x=_
  rw [hl,hp,reverse_inv c hr]

theorem backField_ae (c : E d) {r : ℝ} (hr : 0<r)
    (himage : imageOpen c hr D≤Ω)
    (v : Lp V 2 (volume.restrict (Ω:Set (E d)))) :
    backField c hr D Ω v =ᵐ[volume.restrict (D:Set (E d))]
      fun x => v (map c r x) := by
  let z := zeroExtendL2 (Ω:Set (E d)) Ω.isOpen.measurableSet v
  have hz := ae_map c hr (zeroExtendL2_coeFn (Ω:Set (E d)) Ω.isOpen.measurableSet v)
  filter_upwards [restrictL2_coeFn (D:Set (E d))
      (pull (-r⁻¹ • c) (inv_pos.mpr hr) z),
    ae_restrict_of_ae (pull_ae (-r⁻¹ • c) (inv_pos.mpr hr) z),
    ae_restrict_of_ae hz,ae_restrict_mem D.isOpen.measurableSet] with x hl hp hz hx
  change restrictL2 _ _ x=_
  rw [hl,hp,reverse_inv c hr,hz,indicator_of_mem (himage ⟨x,hx,rfl⟩)]

/-- The finite endpoint is handled through the actual essential bound;
the infinite endpoint is retained literally. -/
theorem backField_essentialSup_le (c : E d) {r : ℝ} (hr : 0<r)
    (himage : imageOpen c hr D≤Ω)
    (v : Lp V 2 (volume.restrict (Ω:Set (E d)))) :
    eLpNorm (backField c hr D Ω v : E d→V) ∞ (volume.restrict (D:Set (E d)))≤
      eLpNorm (v:E d→V) ∞ (volume.restrict (Ω:Set (E d))) := by
  let N := eLpNorm (v:E d→V) ∞ (volume.restrict (Ω:Set (E d)))
  by_cases hN : N=⊤
  · change _≤N
    rw [hN]
    exact le_top
  have hb : ∀ᵐ y ∂volume.restrict (Ω:Set (E d)), ‖v y‖≤N.toReal := by
    have he := enorm_ae_le_eLpNormEssSup v (volume.restrict (Ω:Set (E d)))
    rw [← eLpNorm_exponent_top] at he
    filter_upwards [he] with y hy
    simpa only [toReal_enorm] using (ENNReal.toReal_le_toReal enorm_ne_top hN).mpr hy
  have hb' := ae_map_restrict c hr D.isOpen.measurableSet Ω.isOpen.measurableSet
    (fun x hx => himage ⟨x,hx,rfl⟩) hb
  change _≤N
  rw [← ENNReal.ofReal_toReal hN,eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [backField_ae c hr himage v,hb'] with x hx hb
  simpa only [hx] using hb

end Fields

theorem test_at_map (c : E d) {r : ℝ} (hr : 0<r)
    (φ : TestFunction D ℝ ⊤) (x : E d) : test c hr D φ (map c r x)=φ x :=
  similarityTestFunction_at_map (LinearIsometryEquiv.refl ℝ (E d)) c hr.ne' D φ x

theorem test_fderiv_at_map (c : E d) {r : ℝ} (hr : 0<r)
    (φ : TestFunction D ℝ ⊤) (x a : E d) :
    fderiv ℝ (test c hr D φ : E d→ℝ) (map c r x) a=
      r⁻¹*fderiv ℝ (φ:E d→ℝ) x a := by
  have hd := (similarityTransport_hasFDerivAt
    (LinearIsometryEquiv.refl ℝ (E d)) c r (map c r x)
    (φ.contDiff.differentiable (by simp) _)).fderiv
  change fderiv ℝ (similarityTransport _ c r (φ:E d→ℝ)) (map c r x) a=_
  rw [hd,similarityInv_map _ _ hr.ne']
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smul_apply,
    map_smul,smul_eq_mul]
  rfl

theorem integral_test_over (φ : TestFunction D ℝ ⊤) (f : E d→ℝ) :
    (∫ x in (D:Set (E d)), f x*φ x)=∫ x:E d, f x*φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)),mul_zero]

theorem integral_test_derivative_over (φ : TestFunction D ℝ ⊤)
    (f : E d→ℝ) (a : E d) :
    (∫ x in (D:Set (E d)), f x*fderiv ℝ (φ:E d→ℝ) x a)=
      ∫ x:E d, f x*fderiv ℝ (φ:E d→ℝ) x a := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h)),
    ContinuousLinearMap.zero_apply,mul_zero]

/-- A zero-extended L2 field can be paired with a supported test without
claiming that this extension is weakly differentiable. -/
theorem zeroExtend_test_integral (v : Lp ℝ 2 (volume.restrict (Ω:Set (E d))))
    (φ : TestFunction Ω ℝ ⊤) (a : E d) :
    (∫ x:E d, zeroExtendL2 (Ω:Set (E d)) Ω.isOpen.measurableSet v x*
      fderiv ℝ (φ:E d→ℝ) x a)=
      ∫ x in (Ω:Set (E d)), v x*fderiv ℝ (φ:E d→ℝ) x a := by
  calc
    _ = ∫ x:E d, (Ω:Set (E d)).indicator
        (fun y => v y*fderiv ℝ (φ:E d→ℝ) y a) x := by
      apply integral_congr_ae
      filter_upwards [zeroExtendL2_coeFn (Ω:Set (E d)) Ω.isOpen.measurableSet v] with x hx
      rw [hx]
      by_cases h : x∈(Ω:Set (E d))
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h,zero_mul]
    _ = _ := integral_indicator Ω.isOpen.measurableSet

theorem zeroExtend_gradient_test_integral
    (v : Lp (E d) 2 (volume.restrict (Ω:Set (E d))))
    (φ : TestFunction Ω ℝ ⊤) (a : E d) :
    (∫ x:E d, inner ℝ (zeroExtendL2 (Ω:Set (E d)) Ω.isOpen.measurableSet v x) a*φ x)=
      ∫ x in (Ω:Set (E d)), inner ℝ (v x) a*φ x := by
  calc
    _ = ∫ x:E d, (Ω:Set (E d)).indicator (fun y => inner ℝ (v y) a*φ y) x := by
      apply integral_congr_ae
      filter_upwards [zeroExtendL2_coeFn (Ω:Set (E d)) Ω.isOpen.measurableSet v] with x hx
      rw [hx]
      by_cases h : x∈(Ω:Set (E d))
      · rw [indicator_of_mem h, indicator_of_mem h]
      · rw [indicator_of_notMem h, indicator_of_notMem h, inner_zero_left,zero_mul]
    _ = _ := integral_indicator Ω.isOpen.measurableSet

end RitzPk.Completion.SuppliedSimilarity
