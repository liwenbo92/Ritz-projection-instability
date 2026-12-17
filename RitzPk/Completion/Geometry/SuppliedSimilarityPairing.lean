import RitzPk.Completion.Geometry.SuppliedSimilarityProbe

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.SuppliedSimilarity
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical ENNReal Distributions

variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

def place (c : E d) {r : ℝ} (hr : 0<r) (himage : imageOpen c hr D≤Ω)
    (z : H01 D) : H01 Ω := H01_inclusion himage (compensated c hr D z)

theorem place_value_ae (c : E d) {r : ℝ} (hr : 0<r)
    (himage : imageOpen c hr D≤Ω) (z : H01 D) :
    H01_value Ω (place c hr himage z) =ᵐ[volume]
      fun x => (r^(d-2))⁻¹ * H01_value D z (inv c r x) := by
  change H01_value (imageOpen c hr D) ((r^(d-2))⁻¹ • H01L c hr D z)=ᵐ[volume] _
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (r^(d-2))⁻¹
      (H01_value (imageOpen c hr D) (H01L c hr D z)),H01L_value_ae c hr D z] with x hs hv
  simp only [hs,Pi.smul_apply,hv,smul_eq_mul]

theorem place_gradient_ae (c : E d) {r : ℝ} (hr : 0<r)
    (himage : imageOpen c hr D≤Ω) (z : H01 D) :
    H01_gradient Ω (place c hr himage z) =ᵐ[volume]
      fun x => ((r^(d-2))⁻¹*r⁻¹) • H01_gradient D z (inv c r x) := by
  change H01_gradient (imageOpen c hr D) ((r^(d-2))⁻¹ • H01L c hr D z)=ᵐ[volume] _
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul (r^(d-2))⁻¹
      (H01_gradient (imageOpen c hr D) (H01L c hr D z)),H01L_gradient_ae c hr D z]
      with x hs hg
  simp only [hs,Pi.smul_apply,hg,smul_smul]

theorem compensated_gradient_factor (hd : 2≤d) {r : ℝ} (hr : 0<r) :
    (r^(d-2))⁻¹*r⁻¹=r*(r^d)⁻¹ := by
  have he : r^d=r^(d-2)*r^2 := by rw [← pow_add,Nat.sub_add_cancel hd]
  rw [he,pow_two]
  field_simp [hr.ne',pow_ne_zero (d-2) hr.ne']

/-- No polynomial premise is needed for this analytic identity. -/
theorem backField_pair (hd : 2≤d) (c : E d) {r : ℝ} (hr : 0<r)
    (himage : imageOpen c hr D≤Ω)
    (g : Lp (E d) 2 (volume.restrict (Ω:Set (E d)))) (z : H01 D) :
    (∫ x in (D:Set (E d)), inner ℝ ((r • backField c hr D Ω g) x) (H01_gradient D z x))=
      ∫ x in (Ω:Set (E d)), inner ℝ (g x) (H01_gradient Ω (place c hr himage z) x) := by
  let g0 := zeroExtendL2 (Ω:Set (E d)) Ω.isOpen.measurableSet g
  have hleft : (∫ x in (D:Set (E d)),
      inner ℝ ((r • backField c hr D Ω g) x) (H01_gradient D z x))=
      r*(∫ x:E d, inner ℝ (g0 (map c r x)) (H01_gradient D z x)) := by
    calc
      _ = ∫ x in (D:Set (E d)), r*inner ℝ (g0 (map c r x)) (H01_gradient D z x) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul r (backField c hr D Ω g),
          backField_zeroExtension_ae c hr D Ω g] with x hs hg
        rw [hs,Pi.smul_apply,hg,real_inner_smul_left]
      _ = r*(∫ x in (D:Set (E d)), inner ℝ (g0 (map c r x)) (H01_gradient D z x)) :=
        integral_const_mul _ _
      _ = _ := by
        congr 1
        apply setIntegral_eq_integral_of_ae_compl_eq_zero
        filter_upwards [(H01_zero_outside D z.property).2] with x hx hnot
        rw [show H01_gradient D z x = 0 from hx hnot,inner_zero_right]
  have hright : (∫ x in (Ω:Set (E d)),
      inner ℝ (g x) (H01_gradient Ω (place c hr himage z) x))=
      ((r^(d-2))⁻¹*r⁻¹)*
        (∫ x:E d, inner ℝ (g0 x) (H01_gradient D z (inv c r x))) := by
    calc
      _ = ∫ x:E d, inner ℝ (g0 x) (H01_gradient Ω (place c hr himage z) x) := by
        rw [← integral_indicator Ω.isOpen.measurableSet]
        apply integral_congr_ae
        filter_upwards [zeroExtendL2_coeFn (Ω:Set (E d)) Ω.isOpen.measurableSet g] with x hx
        rw [hx]
        by_cases h : x∈(Ω:Set (E d))
        · rw [indicator_of_mem h,indicator_of_mem h]
        · rw [indicator_of_notMem h,indicator_of_notMem h,inner_zero_left]
      _ = ∫ x:E d, ((r^(d-2))⁻¹*r⁻¹)*
          inner ℝ (g0 x) (H01_gradient D z (inv c r x)) := by
        apply integral_congr_ae
        filter_upwards [place_gradient_ae c hr himage z] with x hx
        rw [hx,real_inner_smul_right]
      _ = _ := integral_const_mul _ _
  have hc := integral_map c hr (fun x => inner ℝ (g0 x) (H01_gradient D z (inv c r x)))
  simp only [inv_map c hr] at hc
  rw [hleft,hright,compensated_gradient_factor hd hr,mul_assoc,← hc]

section Probes
variable (c : E d) {r : ℝ} (hr : 0<r) (himage : imageOpen c hr D≤Ω)
  (M : MappedMesh D) (N : MappedMesh Ω)
  (parent : Fin M.n → Fin N.n) (A : Fin M.n → E d →ᵃ[ℝ] E d)
  (hA : ∀ j, MapsTo (A j) (M.T j).refCell (N.T (parent j)).refCell)
  (hmap : ∀ j ξ, ξ∈(M.T j).refCell →
    (N.T (parent j)).forward (A j ξ)=map c r ((M.T j).forward ξ)) (k : ℕ)

theorem backProbe_pair (hd : 2≤d) (v : FreeMappedProbe N (fun _=>k)) (z : H01 D) :
    freeMappedPair (backProbe c hr himage M N parent A hA hmap k v) z=
      freeMappedPair v (place c hr himage z) := backField_pair hd c hr himage v.gradient z

include hA hmap in
theorem place_freeReaction (hd : 2≤d) (z : H01 D) {C : ℝ} (hC : 0≤C)
    (hreact : ∀ v : FreeMappedProbe M (fun _=>k), freeMappedSup v≠⊤ →
      |freeMappedPair v z|≤C*(freeMappedSup v).toReal) :
    ∀ v : FreeMappedProbe N (fun _=>k), freeMappedSup v≠⊤ →
      |freeMappedPair v (place c hr himage z)|≤C*(freeMappedSup v).toReal := by
  intro v hv
  let w := backProbe c hr himage M N parent A hA hmap k v
  have hs : freeMappedSup w≤freeMappedSup v := backProbe_sup_le c hr himage M N parent A hA hmap k v
  have hf : freeMappedSup w≠⊤ := ne_top_of_le_ne_top hv hs
  rw [← backProbe_pair c hr himage M N parent A hA hmap k hd v z]
  exact (hreact w hf).trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hv hs) hC)

end Probes

end RitzPk.Completion.SuppliedSimilarity
