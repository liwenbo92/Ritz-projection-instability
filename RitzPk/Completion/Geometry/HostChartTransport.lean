import RitzPk.Completion.Geometry.HostNullTransport
import RitzPk.Completion.Core.Domains

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Metric
open scoped ENNReal NNReal

variable {d : ℕ}

theorem closedCell_forward_lipschitz (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) :
    LipschitzOnWith ⟨L,hL.1.le⟩ T.forward T.refCell := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  exact (hL.2 x hx y hy).2

theorem closedCell_inverse_lipschitz (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) :
    LipschitzOnWith ⟨L,hL.1.le⟩ T.inverse T.cell := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have h := (hL.2 (T.inverse x) (T.mapsInverse hx)
    (T.inverse y) (T.mapsInverse hy)).1
  rw [T.rightInverse hx,T.rightInverse hy] at h
  exact ((div_le_iff₀ hL.1).mp h).trans_eq (mul_comm _ _)

theorem closedCell_image_null (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) {s : Set (E d)}
    (hsub : s ⊆ T.refCell) (hs : volume s = 0) : volume (T.forward '' s) = 0 :=
  chart_image_null T (closedCell_forward_lipschitz T hL) hsub hs

theorem closedCell_inverse_image_null (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) {s : Set (E d)}
    (hsub : s ⊆ T.cell) (hs : volume s = 0) : volume (T.inverse '' s) = 0 :=
  chart_inverse_image_null T (closedCell_inverse_lipschitz T hL) hsub hs

theorem closedCell_ae_forward (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) {P : E d → Prop}
    (hP : ∀ᵐ x ∂volume.restrict T.cell, P x) :
    ∀ᵐ y ∂volume.restrict T.refCell, P (T.forward y) :=
  chart_ae_forward T (closedCell_inverse_lipschitz T hL) hP

theorem closedCell_ae_inverse (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) {P : E d → Prop}
    (hP : ∀ᵐ y ∂volume.restrict T.refCell, P y) :
    ∀ᵐ x ∂volume.restrict T.cell, P (T.inverse x) :=
  chart_ae_inverse T (closedCell_forward_lipschitz T hL) hP

/-- A genuine restricted cell, using the original functions globally.
Only the two sets are restricted. No new chart is selected. -/
def restrictCell (T : MappedCell d) (K : Set (E d))
    (hK : IsCompact K) (hsub : K ⊆ T.refCell) : MappedCell d where
  cell := T.forward '' K
  compactCell := hK.image_of_continuousOn (T.forwardCont.mono hsub)
  refCell := K
  boundedRef := hK.isBounded
  forward := T.forward
  inverse := T.inverse
  mapsForward := fun x hx => ⟨x,hx,rfl⟩
  mapsInverse := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [T.leftInverse (hsub hx)]
  leftInverse := fun _ hx => T.leftInverse (hsub hx)
  rightInverse := by
    rintro _ ⟨x,hx,rfl⟩
    rw [T.leftInverse (hsub hx)]
  forwardCont := T.forwardCont.mono hsub
  inverseCont := T.inverseCont.mono ((Set.image_mono hsub).trans T.mapsForward.image_subset)
  inverseMeasurable := T.inverseMeasurable

@[simp] theorem restrictCell_physicalPolynomial (T : MappedCell d)
    (K : Set (E d)) (hK : IsCompact K) (hsub : K ⊆ T.refCell)
    {k : ℕ} (c : Coefficients d k) :
    (restrictCell T K hK hsub).physicalPolynomial c = T.physicalPolynomial c := rfl

/-- Exact full reference restriction to the parent, suitable for the
original fixed-refinement and unchanged-host interfaces. -/
theorem restrictCell_parent (T : MappedCell d) (K : Set (E d))
    (hK : IsCompact K) (hsub : K ⊆ T.refCell) :
    MapsTo (AffineMap.id ℝ (E d)) (restrictCell T K hK hsub).refCell T.refCell ∧
      EqOn (restrictCell T K hK hsub).forward
        (T.forward ∘ AffineMap.id ℝ (E d)) (restrictCell T K hK hsub).refCell :=
  ⟨hsub,fun _ _ => rfl⟩

theorem restrictCell_biLipschitz (T : MappedCell d) (K : Set (E d))
    (hK : IsCompact K) (hsub : K ⊆ T.refCell) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) :
    ClosedCellBiLipschitz (restrictCell T K hK hsub) L :=
  ⟨hL.1,fun x hx y hy => hL.2 x (hsub hx) y (hsub hy)⟩

/-- Actual affine reference reparametrization. Its physical carrier is
unchanged and both inverse laws hold on the complete new reference cell. -/
def reparametrizeCell (T : MappedCell d) (A : E d ≃ᵃ[ℝ] E d) : MappedCell d where
  cell := T.cell
  compactCell := T.compactCell
  refCell := A.symm '' T.refCell
  boundedRef := ((chart_ref_compact T).image
    A.symm.toAffineMap.continuous_of_finiteDimensional).isBounded
  forward := T.forward ∘ A
  inverse := A.symm ∘ T.inverse
  mapsForward := by
    rintro _ ⟨x,hx,rfl⟩
    simpa only [Function.comp_apply,A.apply_symm_apply] using T.mapsForward hx
  mapsInverse := fun x hx => ⟨T.inverse x,T.mapsInverse hx,rfl⟩
  leftInverse := by
    rintro _ ⟨x,hx,rfl⟩
    simp only [Function.comp_apply,A.apply_symm_apply,T.leftInverse hx]
  rightInverse := by
    intro x hx
    simp only [Function.comp_apply,A.apply_symm_apply,T.rightInverse hx]
  forwardCont := T.forwardCont.comp A.toAffineMap.continuous_of_finiteDimensional.continuousOn
    (by rintro _ ⟨x,hx,rfl⟩; simpa using hx)
  inverseCont := A.symm.toAffineMap.continuous_of_finiteDimensional.continuousOn.comp
    T.inverseCont (mapsTo_univ _ _)
  inverseMeasurable := A.symm.toAffineMap.continuous_of_finiteDimensional.measurable.comp
    T.inverseMeasurable

theorem reparametrizeCell_parent (T : MappedCell d) (A : E d ≃ᵃ[ℝ] E d) :
    BijOn A (reparametrizeCell T A).refCell T.refCell ∧
      EqOn (reparametrizeCell T A).forward (T.forward ∘ A)
        (reparametrizeCell T A).refCell := by
  refine ⟨⟨?_,A.injective.injOn,?_⟩,fun _ _ => rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    simpa using hx
  · intro x hx
    exact ⟨A.symm x,⟨x,hx,rfl⟩,A.apply_symm_apply x⟩

/-- Intersection geometry uses the actual one-chart injection. -/
theorem chart_image_inter (T : MappedCell d) {K N : Set (E d)}
    (hK : K ⊆ T.refCell) (hN : N ⊆ T.refCell) :
    T.forward '' (K ∩ N) = (T.forward '' K) ∩ (T.forward '' N) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩
  · rintro _ ⟨⟨x,hx,rfl⟩,y,hy,hxy⟩
    have he : y=x := chart_forward_injOn T (hN hy) (hK hx) hxy
    subst y
    exact ⟨x,⟨hx,hy⟩,rfl⟩

theorem chart_image_diff (T : MappedCell d) {K N : Set (E d)}
    (hK : K ⊆ T.refCell) (hN : N ⊆ T.refCell) :
    T.forward '' (K \ N) = (T.forward '' K) \ (T.forward '' N) := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨x,hx.1,rfl⟩,?_⟩
    rintro ⟨y,hy,hxy⟩
    exact hx.2 ((chart_forward_injOn T (hN hy) (hK hx.1) hxy) ▸ hy)
  · rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
    exact ⟨x,⟨hx,fun h => hn ⟨x,h,rfl⟩⟩,rfl⟩

/-- The literal reference AE partition gives the physical AE partition;
the nonlinear chart does not require determinant evaluation here. -/
theorem chart_images_aeDisjoint (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) {K N : Set (E d)}
    (hK : K ⊆ T.refCell) (hN : N ⊆ T.refCell)
    (hKN : AEDisjoint volume K N) :
    AEDisjoint volume (T.forward '' K) (T.forward '' N) := by
  change volume ((T.forward '' K) ∩ (T.forward '' N))=0
  rw [← chart_image_inter T hK hN]
  exact closedCell_image_null T hL (inter_subset_left.trans hK) hKN

end RitzPk.Completion.Geometry.Host
