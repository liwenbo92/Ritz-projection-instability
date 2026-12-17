import RitzPk.Completion.Geometry.HostLowShellRecentered

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical Pointwise
open RitzMain.Geometry.OrderedRefinement

variable {d : ℕ} {Q : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqLowPrescribed : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

theorem exists_lowShell_prescribedBoundary (hd : 0<d)
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hQ : (Q : Set (E d))=interior (affineBasisHull b))
    (B : BoundaryFittedMesh Q) (q : E d) (hq : q∈(Q : Set (E d)))
    (L r Cm κ : ℝ) (hL : 0<L) (hr : 0<r) (hCm : 0<Cm) (hκ : 0<κ) :
    ∃ σcap c κref : ℝ, 0<σcap ∧ σcap≤1 ∧ 0<c ∧ 0<κref ∧
      ∀ (a : E d) (A : E d ≃L[ℝ] E d),
        ‖A.toContinuousLinearMap‖≤L → ‖A.symm.toContinuousLinearMap‖≤L →
        closedBall a r⊆interior (affineBasisHull b) →
        ∀ (σ h : ℝ) (hσ : 0<σ), σ≤σcap → 0<h → h≤1 →
        ∀ R : BoundaryFittedMesh Q, R.ShapeBound κ → Cm*h≤R.minDiameter →
          traceFaceSets R (frontier (Q : Set (E d)))=
            traceFaceSets B (frontier (Q : Set (E d))) →
          ∃ F : BoundaryFittedMesh Q,
            traceFaceSets F (frontier (Q : Set (E d)))=
              traceFaceSets B (frontier (Q : Set (E d))) ∧
            lowAffineInsertion a A σ hσ '' closure (Q : Set (E d))⊆interior (affineBasisHull b) ∧
            (∀ s∈R.complex.faces,s.image (lowAffineInsertion a A σ hσ).toAffineMap∈F.complex.faces) ∧
            (∀ s∈F.complex.faces,
              (∃ t∈R.complex.faces,s=t.image (lowAffineInsertion a A σ hσ).toAffineMap) ∨
                Disjoint (convexHull ℝ (s : Set (E d)))
                  (lowAffineInsertion a A σ hσ '' (Q : Set (E d)))) ∧
            c*σ*h≤F.minDiameter ∧ F.ShapeBound κref := by
  letI : NeZero d := ⟨by omega⟩
  have hqK : q∈interior (affineBasisHull b) := hQ ▸ hq
  obtain ⟨δ,hδ,hδ1,hδinside,hclear⟩ := exists_lowShell_fixedInnerHost b q hqK r hr
  let e := innerHomothety q δ hδ
  let bc := lowShellAffineBasis b e
  let Uc := referenceAffineOpen e Q
  have hUc : (Uc : Set (E d))=interior (affineBasisHull bc) := by
    change e '' (Q : Set (E d))=_
    erw [lowShellAffineBasis_hull,← e.toHomeomorphOfFiniteDimensional.image_interior,hQ] <;> rfl
  have hback : e.symm '' (Uc : Set (E d))=(Q : Set (E d)) := by
    change e.symm '' (e '' (Q : Set (E d)))=_
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      simpa only [e.symm_apply_apply] using hy
    · intro hx
      exact ⟨e x,⟨x,hx,rfl⟩,e.symm_apply_apply x⟩
  have hclosure : closure (Q : Set (E d))=affineBasisHull b := by
    rw [hQ]
    exact Subset.antisymm (closure_minimal interior_subset (affineBasisHull_isCompact b).isClosed)
      (affineBasisHull_subset_closure_interior b)
  let Binner := SuppliedFamily.unsplitReferenceTemplate b hQ
  let V := basisCellVertices b
  have hV : convexHull ℝ (V : Set (E d))=affineBasisHull b := by erw [coe_basisCellVertices b] <;> rfl
  have hinnerSpace : Binner.complex.space=convexHull ℝ (V : Set (E d)) := by
    erw [fullSimplexComplex_space b,hV] <;> rfl
  have houterSpace : B.complex.space=convexHull ℝ (V : Set (E d)) := by
    rw [B.carrier_eq,hclosure,hV]
  have hQpoly : (Q : Set (E d))=interior (convexHull ℝ (V : Set (E d))) := by rw [hV]; exact hQ
  obtain ⟨ap,κp,hap,hκp,hpadding⟩ := SuppliedFamily.translated_two_template_padding_exists
    hd b V Binner B hinnerSpace houterSpace hQpoly q hq hδ hδ1
  obtain ⟨σcap,ci,κi,hcap,hcap1,hci,hκi,hinner⟩ := exists_lowShell_uncenteredUnsplit
    hd b hQ B q hq bc hUc L (r/2) Cm κ hL (half_pos hr) hCm hκ
  let D : ℝ := δ+δ⁻¹+1
  have hD : 0<D := by dsimp only [D]; positivity
  obtain ⟨heLip,heInv⟩ := lowShell_contraction_lipschitz q hδ
  let c : ℝ := min (δ*ci/D) ap
  let κref : ℝ := max (D^2*κi) κp
  have hc : 0<c := lt_min (div_pos (mul_pos hδ hci) hD) hap
  have hκref : 0<κref := hκp.trans_le (le_max_right _ _)
  refine ⟨σcap,c,κref,hcap,hcap1,hc,hκref,?_⟩
  intro a A hA hAi ha σ h hσ hσcap hh hh1 R hRshape hRmin hRtrace
  obtain ⟨G,hGtrace,hGpatch,hGcore,hGoutside,hGmin,hGshape⟩ :=
    hinner a A hA hAi (hclear a ha) σ h hσ hσcap hh hh1 R hRshape hRmin hRtrace
  let Rback := referenceAffineMeshOn e.symm G hback
  have heBasis (i : Fin (d+1)) : e.symm (bc i)=b i := e.symm_apply_apply (b i)
  have hRbackTrace : traceFaceSets Rback (frontier (Q : Set (E d)))=
      traceFaceSets Binner (frontier (Q : Set (E d))) :=
    lowShell_affine_unsplit_trace bc b hUc hQ e.symm heBasis hback G hGtrace
  have hUcne : (Uc : Set (E d)).Nonempty := (show (Q : Set (E d)).Nonempty from ⟨q,hq⟩).image e
  have hRb := lowShell_affineMesh_minimum_shape G hUcne e.symm hD heInv heLip hGshape
  obtain ⟨F,hFtrace,hFcore,hFoutside,hFbounds⟩ := hpadding Rback hRbackTrace
  obtain ⟨hFmin,hFshape⟩ := hFbounds (D^2*κi) hRb.2
  let I := lowAffineInsertion a A σ hσ
  have hrecover (s : Finset (E d)) : (s.image e.symm.toAffineMap).image e.toAffineMap=s := by
    rw [Finset.image_image]
    have heq : (e.toAffineMap : E d → E d) ∘ e.symm.toAffineMap=id := by
      funext x
      exact e.apply_symm_apply x
    rw [heq,Finset.image_id]
  have hpatchUc : I '' (Q : Set (E d))⊆(Uc : Set (E d)) := by
    rw [hUc]
    exact (Set.image_mono subset_closure).trans hGpatch
  refine ⟨F,hFtrace,?_,?_,?_,?_,hFshape⟩
  · apply hGpatch.trans
    rw [lowShellAffineBasis_hull]
    exact interior_subset.trans hδinside
  · intro s hs
    have hRbCore : (s.image I.toAffineMap).image e.symm.toAffineMap∈Rback.complex.faces :=
      simplicialComplexAffineImage_image_face G.complex e.symm.toAffineMap e.symm.injective (hGcore s hs)
    have hout := hFcore _ hRbCore
    erw [hrecover] at hout
    exact hout
  · intro s hs
    rcases hFoutside s hs with ⟨t,ht,he⟩ | hmiss
    · obtain ⟨u,hu,rfl⟩ := (simplicialComplexAffineImage_mem_faces
        G.complex e.symm.toAffineMap e.symm.injective t).mp ht
      rw [hrecover] at he
      subst s
      exact hGoutside u hu
    · exact Or.inr (hmiss.mono_right hpatchUc)
  · have hcanonical : ci*σ*h/D≤Rback.minDiameter :=
      (div_le_div_of_nonneg_right hGmin hD.le).trans hRb.1
    apply le_trans _ hFmin
    apply le_min
    · calc
        c*σ*h≤(δ*ci/D)*σ*h :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hσ.le) hh.le
        _=δ*(ci*σ*h/D) := by ring
        _≤δ*Rback.minDiameter := mul_le_mul_of_nonneg_left hcanonical hδ.le
    · have hσ1 : σ≤1 := hσcap.trans hcap1
      have hσh : σ*h≤1 := (mul_le_mul hσ1 hh1 hh.le (by norm_num)).trans_eq (by ring)
      calc
        c*σ*h=c*(σ*h) := by ring
        _≤c := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hσh hc.le
        _≤ap := min_le_right _ _

end RitzPk.Completion.Geometry.Host
