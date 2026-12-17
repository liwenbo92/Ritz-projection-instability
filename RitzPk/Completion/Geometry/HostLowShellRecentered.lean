import RitzPk.Completion.Geometry.HostLowShellArbitraryScale
import RitzPk.Completion.Geometry.HostLowShellClearance

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open RitzMain.Geometry.OrderedRefinement
open scoped Classical Pointwise

variable {d : ℕ} {Q U : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqShellRC : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

theorem lowShell_recenter_insertion (a q : E d) (A : E d ≃L[ℝ] E d)
    (σ : ℝ) (hσ : 0<σ) :
    (referenceTranslation (-q)).trans (lowAffineInsertion (a+σ • A.symm q) A σ hσ)=
      lowAffineInsertion a A σ hσ := by
  ext ξ
  simp only [AffineEquiv.trans_apply,referenceTranslation_apply,lowAffineInsertion_apply,
    map_add,map_neg,smul_add,smul_neg]
  abel

theorem lowShell_recenter_cap {L r σ : ℝ} (q : E d)
    (hL : 0<L) (hr : 0<r) (hσ : 0<σ)
    (hcap : σ≤r/(4*L*(‖q‖+1))) : σ*L*‖q‖≤r/4 := by
  have hden : 0<4*L*(‖q‖+1) := by positivity
  have hh := (le_div_iff₀ hden).mp hcap
  have hextra : 0≤σ*L := mul_nonneg hσ.le hL.le
  nlinarith

theorem exists_lowShell_uncenteredUnsplit (hd : 0<d)
    (b₀ : AffineBasis (Fin (d+1)) ℝ (E d))
    (hQ : (Q : Set (E d))=interior (affineBasisHull b₀))
    (B : BoundaryFittedMesh Q) (q : E d) (hq : q∈(Q : Set (E d)))
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hU : (U : Set (E d))=interior (affineBasisHull b))
    (L r Cm κ : ℝ) (hL : 0<L) (hr : 0<r) (hCm : 0<Cm) (hκ : 0<κ) :
    ∃ σcap c κout : ℝ, 0<σcap ∧ σcap≤1 ∧ 0<c ∧ 0<κout ∧
      ∀ (a : E d) (A : E d ≃L[ℝ] E d),
        ‖A.toContinuousLinearMap‖≤L → ‖A.symm.toContinuousLinearMap‖≤L →
        closedBall a r⊆interior (affineBasisHull b) →
        ∀ (σ h : ℝ) (hσ : 0<σ), σ≤σcap → 0<h → h≤1 →
        ∀ R : BoundaryFittedMesh Q, R.ShapeBound κ → Cm*h≤R.minDiameter →
          traceFaceSets R (frontier (Q : Set (E d)))=
            traceFaceSets B (frontier (Q : Set (E d))) →
          ∃ F : BoundaryFittedMesh U,
            traceFaceSets F (frontier (U : Set (E d)))=
              traceFaceSets (SuppliedFamily.unsplitReferenceTemplate b hU)
                (frontier (U : Set (E d))) ∧
            lowAffineInsertion a A σ hσ '' closure (Q : Set (E d))⊆interior (affineBasisHull b) ∧
            (∀ s∈R.complex.faces,s.image (lowAffineInsertion a A σ hσ).toAffineMap∈F.complex.faces) ∧
            (∀ s∈F.complex.faces,
              (∃ t∈R.complex.faces,s=t.image (lowAffineInsertion a A σ hσ).toAffineMap) ∨
                Disjoint (convexHull ℝ (s : Set (E d)))
                  (lowAffineInsertion a A σ hσ '' (Q : Set (E d)))) ∧
            c*σ*h≤F.minDiameter ∧ F.ShapeBound κout := by
  let T := referenceTranslation (-q)
  let Q₀ := referenceAffineOpen T Q
  let B₀ := referenceAffineMesh T B
  let V₀ := (basisCellVertices b₀).image T.toAffineMap
  have hP₀ : convexHull ℝ (V₀ : Set (E d))=T '' affineBasisHull b₀ := by
    rw [convexHull_finset_affineImage,coe_basisCellVertices]
    rfl
  have hclosure : closure (Q : Set (E d))=affineBasisHull b₀ := by
    rw [hQ]
    exact Subset.antisymm (closure_minimal interior_subset (affineBasisHull_isCompact b₀).isClosed)
      (affineBasisHull_subset_closure_interior b₀)
  have hBspace : B₀.complex.space=convexHull ℝ (V₀ : Set (E d)) := by
    rw [referenceAffineMesh_space,B.carrier_eq,hclosure,← hP₀]
  have hQ₀ : (Q₀ : Set (E d))=interior (convexHull ℝ (V₀ : Set (E d))) := by
    change T '' (Q : Set (E d))=_
    erw [hP₀,← T.toHomeomorphOfFiniteDimensional.image_interior,hQ] <;> rfl
  have h0 : (0 : E d)∈interior (convexHull ℝ (V₀ : Set (E d))) := by
    rw [← hQ₀]
    exact ⟨q,hq,by simp only [T,referenceTranslation_apply,neg_add_cancel]⟩
  obtain ⟨cap,c,κout,hcap,hc,hκout,hmesh⟩ := exists_lowShell_arbitraryScaleUnsplit
    hd b₀ V₀ h0 B₀ hBspace hQ₀ b hU L (r/2) Cm κ hL (half_pos hr) hCm hκ
  let σcap : ℝ := min 1 (min cap (r/(4*L*(‖q‖+1))))
  have hσcap : 0<σcap := lt_min zero_lt_one (lt_min hcap (by positivity))
  refine ⟨σcap,c,κout,hσcap,min_le_left _ _,hc,hκout,?_⟩
  intro a A hA hAi hclear σ h hσ hσmax hh hh1 R hRshape hRmin hRtrace
  let a₀ := a+σ • A.symm q
  have hσcap0 : σ≤cap := hσmax.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hσsmall : σ*L*‖q‖≤r/4 := lowShell_recenter_cap q hL hr hσ
    (hσmax.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hclear₀ : closedBall a₀ (r/2)⊆affineBasisHull b := by
    apply ((closedBall_subset_closedBall (by linarith : r/2≤3*r/4)).trans
      (lowShell_recenter_clearance A hσ.le hL.le hAi hclear hσsmall)).trans interior_subset
  let R₀ := referenceAffineMesh T R
  have hRtrace₀ : traceFaceSets R₀ (frontier (Q₀ : Set (E d)))=
      traceFaceSets B₀ (frontier (Q₀ : Set (E d))) := by
    change traceFaceSets (referenceAffineMesh T R) (frontier (T '' (Q : Set (E d))))=
      traceFaceSets (referenceAffineMesh T B) (frontier (T '' (Q : Set (E d))))
    erw [← T.toHomeomorphOfFiniteDimensional.image_frontier,referenceAffineMesh_trace,referenceAffineMesh_trace,hRtrace]
  have hRmin₀ : Cm*h≤R₀.minDiameter := by
    rw [referenceTranslation_minimum (-q) R ⟨q,hq⟩]
    exact hRmin
  obtain ⟨F,hFtrace,hFpatch,hFcore,hFoutside,hFmin,hFshape⟩ :=
    hmesh a₀ A hA hAi hclear₀ σ h hσ hσcap0 hh hh1 R₀
      (referenceTranslation_shape (-q) R hRshape) hRmin₀ hRtrace₀
  let e := lowAffineInsertion a A σ hσ
  let e₀ := lowAffineInsertion a₀ A σ hσ
  have hcomp : T.trans e₀=e := lowShell_recenter_insertion a q A σ hσ
  have hpoint (ξ : E d) : e₀ (T ξ)=e ξ := congrArg (fun f : E d ≃ᵃ[ℝ] E d => f ξ) hcomp
  have hface (s : Finset (E d)) : (s.image T.toAffineMap).image e₀.toAffineMap=s.image e.toAffineMap := by
    rw [Finset.image_image]
    congr 1
    exact funext hpoint
  refine ⟨F,hFtrace,?_,?_,?_,hFmin,hFshape⟩
  · rintro _ ⟨ξ,hξ,rfl⟩
    rw [← hpoint]
    apply hFpatch
    refine ⟨T ξ,?_,rfl⟩
    erw [← T.toHomeomorphOfFiniteDimensional.image_closure]
    exact ⟨ξ,hξ,rfl⟩
  · intro s hs
    have hin := hFcore (s.image T.toAffineMap)
      (simplicialComplexAffineImage_image_face R.complex T.toAffineMap T.injective hs)
    exact hface s ▸ hin
  · intro s hs
    rcases hFoutside s hs with ⟨t,ht,he⟩ | hmiss
    · obtain ⟨u,hu,rfl⟩ := (simplicialComplexAffineImage_mem_faces
        R.complex T.toAffineMap T.injective t).mp ht
      exact Or.inl ⟨u,hu,he.trans (hface u)⟩
    · apply Or.inr
      apply Set.disjoint_left.mpr
      rintro x hx ⟨ξ,hξ,he⟩
      exact Set.disjoint_left.mp hmiss hx ⟨T ξ,⟨ξ,hξ,rfl⟩,(hpoint ξ).trans he⟩

end RitzPk.Completion.Geometry.Host
