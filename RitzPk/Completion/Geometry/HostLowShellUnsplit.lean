import RitzPk.Completion.Geometry.HostLowShellReferenceMesh

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical Pointwise

variable {d : ℕ} {Q U : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqShellUns : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

theorem exists_lowShell_unsplitInsertions (hd : 0<d)
    (b₀ : AffineBasis (Fin (d+1)) ℝ (E d)) (V : Finset (E d))
    (h0 : (0 : E d)∈interior (convexHull ℝ (V : Set (E d))))
    (B : BoundaryFittedMesh Q)
    (hBspace : B.complex.space=convexHull ℝ (V : Set (E d)))
    (hQ : (Q : Set (E d))=interior (convexHull ℝ (V : Set (E d))))
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hU : (U : Set (E d))=interior (affineBasisHull b))
    (L r : ℝ) (hL : 0<L) (hr : 0<r) :
    ∃ (ρ : ℝ) (hρ : 0<ρ), ∃ ar ac κshell : ℝ,
      0<ar ∧ 0<ac ∧ 0<κshell ∧
      ∀ (p : E d) (A : E d ≃L[ℝ] E d),
        ‖A.toContinuousLinearMap‖≤L → ‖A.symm.toContinuousLinearMap‖≤L →
        closedBall p r⊆affineBasisHull b →
        ∀ (R : BoundaryFittedMesh Q) (κ : ℝ), R.ShapeBound κ →
          traceFaceSets R (frontier (Q : Set (E d)))=
            traceFaceSets B (frontier (Q : Set (E d))) →
          ∀ N : ℕ, ∃ F : BoundaryFittedMesh U,
            traceFaceSets F (frontier (U : Set (E d)))=
              traceFaceSets (SuppliedFamily.unsplitReferenceTemplate b hU)
                (frontier (U : Set (E d))) ∧
            (lowAffineInsertion p A (ρ*lowShellDyadicScale N)
              (mul_pos hρ (lowShellDyadicScale_pos N))) '' closure (Q : Set (E d))⊆
                interior (affineBasisHull b) ∧
            (∀ s∈R.complex.faces,s.image
              (lowAffineInsertion p A (ρ*lowShellDyadicScale N)
                (mul_pos hρ (lowShellDyadicScale_pos N))).toAffineMap∈F.complex.faces) ∧
            (∀ s∈F.complex.faces,
              (∃ t∈R.complex.faces,s=t.image
                (lowAffineInsertion p A (ρ*lowShellDyadicScale N)
                  (mul_pos hρ (lowShellDyadicScale_pos N))).toAffineMap) ∨
                Disjoint (convexHull ℝ (s : Set (E d)))
                  (lowAffineInsertion p A (ρ*lowShellDyadicScale N)
                    (mul_pos hρ (lowShellDyadicScale_pos N)) '' (Q : Set (E d)))) ∧
            (lowShellDyadicScale N*min (ρ*min R.minDiameter ar) ac)/L≤F.minDiameter ∧
            F.ShapeBound (L^2*max κ κshell) := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨ρ,hρ,ar,ac,κs,har,hac,hκs,hfill⟩ := exists_lowShell_uniformFillings
    hd b₀ V h0 B hBspace hQ (L*diam (affineBasisHull b)) (r/L) (div_pos hr hL)
  refine ⟨ρ,hρ,ar,ac,κs,har,hac,hκs,?_⟩
  intro p A hA hAi hclear R κ hRshape hRtrace N
  let σ : ℝ := ρ*lowShellDyadicScale N
  have hσ : 0<σ := mul_pos hρ (lowShellDyadicScale_pos N)
  let e := lowShellReturnMap p A
  have hmember := lowShellHostTuple_mem b p A hL hr hA hAi hclear
  let bn : AffineBasis (Fin (d+1)) ℝ (E d) :=
    lowShellBallHostBasis (div_pos hr hL) ⟨lowShellHostTuple b p A,hmember⟩
  have hbnNorm : ‖(bn : Fin (d+1) → E d)‖≤L*diam (affineBasisHull b) := hmember.1
  have hbnBall : closedBall (0 : E d) (r/L)⊆affineBasisHull bn := hmember.2
  have heBasis (i : Fin (d+1)) : e (bn i)=b i := by
    change e (e.symm (b i))=b i
    exact e.apply_symm_apply (b i)
  have heHull : e '' affineBasisHull bn=affineBasisHull b := by
    erw [affineBasisHull,e.toAffineMap.image_convexHull,← Set.range_comp]
    erw [show e ∘ bn=b from funext heBasis]
    rfl
  obtain ⟨C,hCspace,hCfinite,hCouter,hCpatch,hCcore,hCoutside,hCmin,hCshape⟩ :=
    hfill bn hbnNorm hbnBall R κ hRshape hRtrace N
  obtain ⟨heLip,heInv⟩ := lowShellReturnMap_lipschitz p A hL hA hAi
  obtain ⟨F,hFcomplex,hFouter,hFtrace,hFmin,hFshape⟩ :=
    lowShell_affine_fitted_return bn b hU e heBasis hL heLip heInv C
      hCspace hCfinite hCouter hCmin hCshape
  have hmap (ξ : E d) : e (σ • ξ)=lowAffineInsertion p A σ hσ ξ := by
    simp only [e,lowShellReturnMap_apply,lowAffineInsertion_apply,map_smul]
  refine ⟨F,hFtrace,?_,?_,?_,hFmin,hFshape⟩
  · rintro _ ⟨ξ,hξ,rfl⟩
    erw [← hmap,← heHull,← e.toHomeomorphOfFiniteDimensional.image_interior]
    exact ⟨σ • ξ,hCpatch ⟨ξ,hξ,rfl⟩,rfl⟩
  · intro s hs
    have hface := simplicialComplexAffineImage_image_face C e.toAffineMap e.injective
      (hCcore s hs)
    rw [← hFcomplex] at hface
    erw [← lowShell_scaledReturn_face p A σ hσ s]
    exact hface
  · intro s hs
    rw [hFcomplex] at hs
    obtain ⟨t,ht,rfl⟩ := (simplicialComplexAffineImage_mem_faces C e.toAffineMap e.injective s).mp hs
    rcases hCoutside t ht with ⟨u,hu,rfl⟩ | hmiss
    · exact Or.inl ⟨u,hu,lowShell_scaledReturn_face p A σ hσ u⟩
    · apply Or.inr
      rw [convexHull_finset_affineImage]
      apply Set.disjoint_left.mpr
      rintro x ⟨y,hy,rfl⟩ ⟨ξ,hξ,heξ⟩
      have heq : σ • ξ=y := e.injective ((hmap ξ).trans heξ)
      exact Set.disjoint_left.mp hmiss hy ⟨ξ,hξ,heq⟩

end RitzPk.Completion.Geometry.Host
