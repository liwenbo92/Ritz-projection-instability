import RitzPk.Completion.Core.SuppliedSimilarityLocal
import RitzPk.Completion.Geometry.HostAffineCoordinates

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.SuppliedSimilarity
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical ENNReal Distributions

variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

theorem backField_weak (c : E d) {r : ℝ} (hr : 0<r)
    (himage : imageOpen c hr D≤Ω)
    (f : Lp ℝ 2 (volume.restrict (Ω:Set (E d))))
    (g : Lp (E d) 2 (volume.restrict (Ω:Set (E d))))
    (hw : ∀ (ψ : TestFunction Ω ℝ ⊤) (a : E d),
      (∫ x in (Ω:Set (E d)), f x*fderiv ℝ (ψ:E d→ℝ) x a)=
        -(∫ x in (Ω:Set (E d)), inner ℝ (g x) a*ψ x)) :
    ∀ (φ : TestFunction D ℝ ⊤) (a : E d),
      (∫ x in (D:Set (E d)), backField c hr D Ω f x*fderiv ℝ (φ:E d→ℝ) x a)=
        -(∫ x in (D:Set (E d)), inner ℝ ((r • backField c hr D Ω g) x) a*φ x) := by
  intro φ a
  let ψ : TestFunction Ω ℝ ⊤ := affineExtendTest himage (test c hr D φ)
  let f0 := zeroExtendL2 (Ω:Set (E d)) Ω.isOpen.measurableSet f
  let g0 := zeroExtendL2 (Ω:Set (E d)) Ω.isOpen.measurableSet g
  have hψ : ∀ x, ψ (map c r x)=φ x := test_at_map c hr φ
  have hψd : ∀ x, fderiv ℝ (φ:E d→ℝ) x a=
      r*fderiv ℝ (ψ:E d→ℝ) (map c r x) a := by
    intro x
    change _=r*fderiv ℝ (test c hr D φ:E d→ℝ) (map c r x) a
    rw [test_fderiv_at_map,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]
  have hleft : (∫ x in (D:Set (E d)),
      backField c hr D Ω f x*fderiv ℝ (φ:E d→ℝ) x a)=
      (r*(r^d)⁻¹)*(∫ x in (Ω:Set (E d)), f x*fderiv ℝ (ψ:E d→ℝ) x a) := by
    calc
      _ = ∫ x in (D:Set (E d)), f0 (map c r x)*fderiv ℝ (φ:E d→ℝ) x a := by
        apply integral_congr_ae
        filter_upwards [backField_zeroExtension_ae c hr D Ω f] with x hx
        rw [hx]
      _ = ∫ x:E d, f0 (map c r x)*fderiv ℝ (φ:E d→ℝ) x a :=
        integral_test_derivative_over φ _ a
      _ = ∫ x:E d, r*(f0 (map c r x)*fderiv ℝ (ψ:E d→ℝ) (map c r x) a) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => by dsimp only; rw [hψd x]; ring)
      _ = r*((r^d)⁻¹*(∫ x:E d, f0 x*fderiv ℝ (ψ:E d→ℝ) x a)) := by
        rw [integral_const_mul,integral_map c hr (fun x => f0 x*fderiv ℝ (ψ:E d→ℝ) x a)]
      _ = _ := by rw [zeroExtend_test_integral f ψ a,mul_assoc]
  have hright : (∫ x in (D:Set (E d)),
      inner ℝ ((r • backField c hr D Ω g) x) a*φ x)=
      (r*(r^d)⁻¹)*(∫ x in (Ω:Set (E d)), inner ℝ (g x) a*ψ x) := by
    calc
      _ = ∫ x in (D:Set (E d)), (r*inner ℝ (g0 (map c r x)) a)*φ x := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul r (backField c hr D Ω g),
          backField_zeroExtension_ae c hr D Ω g] with x hs hx
        rw [hs,Pi.smul_apply,hx,real_inner_smul_left]
      _ = ∫ x:E d, (r*inner ℝ (g0 (map c r x)) a)*φ x :=
        integral_test_over φ _
      _ = ∫ x:E d, r*(inner ℝ (g0 (map c r x)) a*ψ (map c r x)) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => by dsimp only; rw [hψ x]; ring)
      _ = r*((r^d)⁻¹*(∫ x:E d, inner ℝ (g0 x) a*ψ x)) := by
        rw [integral_const_mul,integral_map c hr (fun x => inner ℝ (g0 x) a*ψ x)]
      _ = _ := by rw [zeroExtend_gradient_test_integral g ψ a,mul_assoc]
  rw [hleft,hright,hw ψ a,mul_neg]

section Cells
variable (c : E d) {r : ℝ} (hr : 0<r)
  (T S : MappedCell d) (A : E d →ᵃ[ℝ] E d)
  (hA : MapsTo A T.refCell S.refCell)
  (hmap : ∀ ξ∈T.refCell, S.forward (A ξ)=map c r (T.forward ξ))

include hr hA hmap
theorem cell_map_mem {x : E d} (hx : x∈T.cell) : map c r x∈S.cell := by
  have h := S.mapsForward (hA (T.mapsInverse hx))
  rwa [hmap _ (T.mapsInverse hx),T.rightInverse hx] at h

theorem cell_inverse_map {x : E d} (hx : x∈T.cell) :
    S.inverse (map c r x)=A (T.inverse x) := by
  have h := S.leftInverse (hA (T.mapsInverse hx))
  rwa [hmap _ (T.mapsInverse hx),T.rightInverse hx] at h

theorem physicalPolynomial_map {k : ℕ} (a : Coefficients d k) :
    ∃ b : Coefficients d k, ∀ x∈T.cell,
      S.physicalPolynomial a (map c r x)=T.physicalPolynomial b x := by
  have hp : (fun ξ => evalPolynomial a (A ξ))∈totalDegreeSpace d k :=
    totalDegree_comp_affine ⟨a,rfl⟩ A
  obtain ⟨b,hb⟩ := (mem_totalDegreeSpace_iff _).mp hp
  refine ⟨b,?_⟩
  intro x hx
  change evalPolynomial a (S.inverse (map c r x))=evalPolynomial b (T.inverse x)
  rw [cell_inverse_map c hr T S A hA hmap hx,hb]

end Cells

section Mesh
variable (c : E d) {r : ℝ} (hr : 0<r)
  (himage : imageOpen c hr D≤Ω) (M : MappedMesh D) (N : MappedMesh Ω)
  (parent : Fin M.n → Fin N.n) (A : Fin M.n → E d →ᵃ[ℝ] E d)
  (hA : ∀ j, MapsTo (A j) (M.T j).refCell (N.T (parent j)).refCell)
  (hmap : ∀ j ξ, ξ∈(M.T j).refCell →
    (N.T (parent j)).forward (A j ξ)=map c r ((M.T j).forward ξ)) (k : ℕ)

def backProbe (v : FreeMappedProbe N (fun _=>k)) : FreeMappedProbe M (fun _=>k) where
  value := backField c hr D Ω v.value
  gradient := r • backField c hr D Ω v.gradient
  polynomial := by
    intro j
    obtain ⟨a,ha⟩ := v.polynomial (parent j)
    obtain ⟨b,hb⟩ := physicalPolynomial_map c hr (M.T j) (N.T (parent j))
      (A j) (hA j) (hmap j) a
    have hmem : MapsTo (map c r) ((M.T j).cell∩(D:Set (E d)))
        ((N.T (parent j)).cell∩(Ω:Set (E d))) := by
      intro x hx
      exact ⟨cell_map_mem c hr (M.T j) (N.T (parent j)) (A j) (hA j) (hmap j) hx.1,
        himage ⟨x,hx.2,rfl⟩⟩
    have ha' := ae_map_restrict c hr
      ((M.T j).compactCell.measurableSet.inter D.isOpen.measurableSet)
      ((N.T (parent j)).compactCell.measurableSet.inter Ω.isOpen.measurableSet) hmem ha
    have hv := (backField_ae c hr himage v.value).filter_mono
      (ae_mono (Measure.restrict_mono_set volume
        (show (M.T j).cell ∩ (D:Set (E d)) ⊆ (D:Set (E d)) from inter_subset_right)))
    refine ⟨b,?_⟩
    filter_upwards [hv,ha',ae_restrict_mem
      ((M.T j).compactCell.measurableSet.inter D.isOpen.measurableSet)] with x hx hp hxcell
    exact hx.trans (hp.trans (hb x hxcell.1))
  weak := backField_weak c hr himage v.value v.gradient v.weak

theorem backProbe_sup_le (v : FreeMappedProbe N (fun _=>k)) :
    freeMappedSup (backProbe c hr himage M N parent A hA hmap k v)≤freeMappedSup v :=
  backField_essentialSup_le c hr himage v.value

end Mesh

end RitzPk.Completion.SuppliedSimilarity
