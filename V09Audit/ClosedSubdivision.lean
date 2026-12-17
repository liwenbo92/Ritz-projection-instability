import RitzPk.CatalogV9Main
import RitzPk.Completion.Geometry.HostAffineCoordinates

/-! D.5 with restrictions required only on each closed reference simplex. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.CatalogV09
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Geometry Geometry.PersistentFixed
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {R : FixedRealization Ω} {M : MappedMesh Ω}

private theorem invertible (X : FixedRefinement R M) (i : Fin M.n) :
    ∃ e : E d ≃ᵃ[ℝ] E d, e.toAffineMap = X.reference i := by
  have hi : InjOn (X.reference i) (M.T i).refCell := by
    intro x hx y hy h
    have he : (M.T i).forward x = (M.T i).forward y := by
      rw [X.forwardIdentity i hx, X.forwardIdentity i hy, Function.comp_apply,
        Function.comp_apply, h]
    exact ((M.T i).leftInverse hx).symm.trans
      ((congrArg (M.T i).inverse he).trans ((M.T i).leftInverse hy))
  have hInt : (interior (M.T i).refCell).Nonempty := by
    rw [← AvailableHost.referenceBasis_hull M i]
    exact affineBasisHull_interior_nonempty _
  obtain ⟨e,he,_⟩ := Host.affineEquivalence_of_reference_bijOn _ _ hInt (X.reference i)
    (show BijOn _ _ (X.reference i '' (M.T i).refCell) from
      ⟨fun _ hx => mem_image_of_mem _ hx,hi,fun _ hx => hx⟩)
  exact ⟨e,he⟩

private def tile (X : FixedRefinement R M) (i : Fin M.n) : MappedCell d :=
  let P := R.mesh.T (X.parent i)
  let K := X.reference i '' (M.T i).refCell
  have hi : K ⊆ P.refCell := (X.referenceInto i).image_subset
  have he : P.forward '' K = (M.T i).cell := by
    rw [show K = _ from rfl, image_image]
    exact (Set.image_congr (X.forwardIdentity i)).symm.trans (FixedChart.forward_image M i)
  { cell := (M.T i).cell
    compactCell := (M.T i).compactCell
    refCell := K
    boundedRef := P.boundedRef.subset hi
    forward := P.forward
    inverse := P.inverse
    mapsForward := fun _ hx => he ▸ mem_image_of_mem P.forward hx
    mapsInverse := by
      rw [← he]
      rintro _ ⟨x,hx,rfl⟩
      rwa [P.leftInverse (hi hx)]
    leftInverse := fun _ hx => P.leftInverse (hi hx)
    rightInverse := by
      rw [← he]
      rintro _ ⟨x,hx,rfl⟩
      rw [P.leftInverse (hi hx)]
    forwardCont := P.forwardCont.mono hi
    inverseCont := P.inverseCont.mono (he ▸ (image_mono hi).trans P.mapsForward.image_subset)
    inverseMeasurable := P.inverseMeasurable }

private def rawMesh (X : FixedRefinement R M) : MappedMesh Ω where
  n := M.n
  nPos := M.nPos
  bounded := M.bounded
  T := tile X
  vertices i := X.reference i ∘ M.vertices i
  independent i := by
    obtain ⟨e,he⟩ := invertible X i
    rw [← he]
    exact (M.independent i).map' _ e.injective
  refSimplex i := by
    change X.reference i '' (M.T i).refCell = _
    rw [M.refSimplex, AffineMap.image_convexHull, Set.range_comp]
  interiorsFit := M.interiorsFit
  interiorsNonempty := M.interiorsNonempty
  cover := M.cover
  aeDisjoint := M.aeDisjoint

private theorem ref_face (X : FixedRefinement R M) (i : Fin M.n) (s : Finset (Fin (d+1))) :
    (rawMesh X).referenceFace i s = X.reference i '' M.referenceFace i s := by
  rw [MappedMesh.referenceFace, MappedMesh.referenceFace, AffineMap.image_convexHull, image_image]
  rfl

private theorem phys_face (X : FixedRefinement R M) (i : Fin M.n) (s : Finset (Fin (d+1))) :
    (rawMesh X).physicalFace i s = M.physicalFace i s := by
  rw [MappedMesh.physicalFace, ref_face X i s, image_image, MappedMesh.physicalFace]
  exact Set.image_congr (fun _ hx =>
    (X.forwardIdentity i (CompatibleNodal.referenceFace_subset M i s hx)).symm)

private theorem compatible (X : FixedRefinement R M) : (rawMesh X).CompatibleMaps := by
  intro i j hij s t hs ht
  rw [phys_face] at hs ht
  obtain ⟨B,hB,hmap⟩ := X.compatible i j hij s t hs ht
  obtain ⟨e,he⟩ := invertible X i
  rw [ref_face,ref_face,← he]
  refine ⟨(X.reference j).comp (B.comp e.symm.toAffineMap),⟨?_,?_,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨B x,hB.mapsTo hx,by simp⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ heq
    obtain ⟨f,hf⟩ := invertible X j
    rw [← hf] at heq
    apply congrArg e.toAffineMap
    apply hB.injOn hx hy
    apply f.injective
    simpa using heq
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩ := hB.surjOn hy
    exact ⟨e x,⟨x,hx,rfl⟩,by simp⟩
  · rintro _ ⟨x,hx,rfl⟩
    change (R.mesh.T (X.parent j)).forward (X.reference j (B (e.symm (e x)))) =
      (R.mesh.T (X.parent i)).forward (e.toAffineMap x)
    rw [e.symm_apply_apply,he]
    exact (X.forwardIdentity j (CompatibleNodal.referenceFace_subset M j t (hB.mapsTo hx))).symm.trans
      ((hmap hx).trans (X.forwardIdentity i (CompatibleNodal.referenceFace_subset M i s hx)))

private def raw (X : FixedRefinement R M) : RawSubdivision R where
  mesh := rawMesh X
  parent := X.parent
  referenceInto i := (X.referenceInto i).image_subset
  forward_eq _ := rfl
  inverse_eq _ := rfl
  faceToFace := by
    intro i j h
    obtain ⟨s,t,hs,ht⟩ := X.faceToFace i j h
    exact ⟨s,t,hs.trans (phys_face X i s).symm,ht.trans (phys_face X j t).symm⟩
  compatible := compatible X
  boundaryFitted := by
    intro x hx
    obtain ⟨i,s,hx,hs⟩ := X.boundaryFitted x hx
    exact ⟨i,s,by rw [phys_face]; exact hx,by rw [phys_face]; exact hs⟩

private def chain {A B : FixedRealization Ω} (X : FixedRefinement A B.mesh)
    (Y : FixedRefinement B M) : FixedRefinement A M where
  parent i := X.parent (Y.parent i)
  reference i := (X.reference (Y.parent i)).comp (Y.reference i)
  referenceInto i := (X.referenceInto _).comp (Y.referenceInto i)
  forwardIdentity i _ hx := (Y.forwardIdentity i hx).trans
    (X.forwardIdentity _ (Y.referenceInto i hx))
  faceToFace := Y.faceToFace
  compatible := Y.compatible
  boundaryFitted := Y.boundaryFitted

private def fromRaw (X : FixedRefinement R M) : FixedRefinement (raw X).realization M where
  parent := id
  reference := X.reference
  referenceInto _ _ hx := mem_image_of_mem _ hx
  forwardIdentity := X.forwardIdentity
  faceToFace := X.faceToFace
  compatible := X.compatible
  boundaryFitted := X.boundaryFitted

private theorem toRawRef {V : FixedRealization Ω} (X : FixedRefinement R V.mesh) :
    Nonempty (FixedRefinement V (raw X).mesh) := by
  choose e he using invertible X
  refine ⟨⟨id,fun i => (e i).symm.toAffineMap,?_,?_,(raw X).faceToFace,
    (raw X).compatible,(raw X).boundaryFitted⟩⟩
  · intro i
    rintro _ ⟨x,hx,rfl⟩
    change (e i).symm (X.reference i x) ∈ (V.mesh.T i).refCell
    rw [← he i]
    simpa using hx
  · intro i
    rintro _ ⟨x,hx,rfl⟩
    change (R.mesh.T (X.parent i)).forward (X.reference i x) =
      (V.mesh.T i).forward ((e i).symm (X.reference i x))
    rw [← he i, AffineEquiv.coe_coe, AffineEquiv.symm_apply_apply]
    rw [X.forwardIdentity i hx,← he i]
    rfl

open PolynomialHistory.NodalImage Geometry.FixedGrid PositiveTests

/-- Equality of physical cells and all labelled faces, with both full-space inclusions. -/
def SameSubdivision (V W : FixedRealization Ω) : Prop :=
  (∃ e : Fin V.mesh.n ≃ Fin W.mesh.n, ∀ i,
    (W.mesh.T (e i)).cell = (V.mesh.T i).cell ∧
    ∀ s, W.mesh.physicalFace (e i) s = V.mesh.physicalFace i s) ∧
  Nonempty (FixedRefinement V W.mesh) ∧ Nonempty (FixedRefinement W V.mesh) ∧
  ∀ k, (W.mesh.pkStage k).V = (V.mesh.pkStage k).V

/-- A finite catalogue of affine restrictions. No agreement of representatives
outside the reference simplex or outside its physical image is assumed. -/
theorem closed_subdivisions {I : Type*} [Fintype I] (P : I → FixedRealization Ω)
    (index : ℕ → I) (V : ℕ → FixedRealization Ω)
    (X : ∀ j, FixedRefinement (P (index j)) (V j).mesh)
    (hd : 2 ≤ d) {κ : ℝ} (hκ : 0 < κ)
    (hs : ∀ j, (V j).mesh.ShapeBound κ) (hne : (Ω : Set (E d)).Nonempty) :
    ∃ B : MappedCatalogue Ω, B.GloballyNormalized ∧
      (∀ j, SameSubdivision (V j) (B.realization j)) ∧
    ∀ k : ℕ, 1 ≤ k →
    (Tendsto (fun j => (V j).mesh.maxDiameter) atTop (𝓝 0) →
      ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
        ∃ v : ((V j).mesh.pkStage k).V, ‖u-(show H01 Ω from v.val)‖ < ε) ∧
    (
    ∃ (ℓ : ℝ) (C : StructuralConstants d Ω) (K : ℝ), 0 < ℓ ∧ 0 < K ∧
    ∀ requested : ℕ → ℕ, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ X : EveryMemberCompletion B k hd C ℓ Λ ν requested,
        X.family.Positive ∧ X.family.H01Converges ∧
        ∃ c β : ℝ, 0 < c ∧ 0 < β ∧ ∀ i,
          let n := X.family.depth i
          let m := linearLevel X.offset X.slope n
          let Y := (X.completion i).finalMesh
          i+1 ≤ n ∧ requested i ≤ m ∧
          (X.completion i).prepared = dyadicMesh (B.realization i) m ∧
          (∀ p, ((V i).mesh.pkStage p).V ≤ (Y.pkStage p).V) ∧
          Y.MetricBounds K ∧
          c * Y.minDiameter ^ (-β) ≤ C.signal*C.growth^n ∧
          C.signal*C.growth^n ≤ X.family.output i ∧
          (3 ≤ d → ‖H01_gradient (X.family.stage i).trial.D
            (H01_test _ (X.family.source i))‖ ≤ C.sourceEnergy*(1/2 : ℝ)^(i+1))) ∧
    ∃ ell : ℝ, 0 < ell ∧
    ∃ C : StructuralConstants d Ω, ∃ A : Buffer C, ∃ K : ℝ, 0 < K ∧ ∀ requested : ℕ → ℕ,
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .real C ell Λ ν,
      ∃ X : SelectedRefiningCompletion B F requested,
      ∃ G : StrongFamily Ω k hd .nonnegative A.constants ell Λ ν,
        G.stage = F.stage ∧ G.logConstant = F.logConstant ∧
        (∀ j, ((F.stage j).output hd (F.source j)).toReal / 5 ≤
          ((G.stage j).output hd (G.source j)).toReal) ∧
        (∀ j, (X.completion j).finalMesh.MetricBounds K ∧
          (X.completion j).prepared = dyadicMesh (B.realization (X.index j))
            (linearLevel X.offset X.slope j)) ∧
        ∃ w, MappedSequence G (fun j => (X.completion j).finalMesh) w := by
  let S j := raw (X j)
  obtain ⟨B,hB,he,h⟩ := corollary_D5 P index S hd hκ hs hne
  have same (j : ℕ) : SameSubdivision (V j) (B.realization j) := by
    obtain ⟨hm,⟨f⟩,⟨g⟩,_⟩ := he j
    obtain ⟨r⟩ := toRawRef (X j)
    let a := chain r f
    let b := chain g (fromRaw (X j))
    refine ⟨?_,⟨a⟩,⟨b⟩,fun k => le_antisymm (b.fullSpace_le k) (a.fullSpace_le k)⟩
    rw [hm]
    exact ⟨Equiv.refl _,fun i => ⟨rfl,fun s =>
      (normal_face _ _ _).trans (phys_face (X j) i s)⟩⟩
  refine ⟨B,hB,same,?_⟩
  intro k hk
  obtain ⟨ha,⟨ℓ,C,K,hℓ,hK,hf⟩,hc⟩ := h k hk
  have spaces (j p : ℕ) : ((V j).mesh.pkStage p).V = ((S j).mesh.pkStage p).V :=
    ((same j).2.2.2 p).symm.trans ((he j).2.2.2 p)
  refine ⟨?_,⟨ℓ,C,K,hℓ,hK,?_⟩,hc⟩
  · intro ht u ε hε
    filter_upwards [ha ht u ε hε] with j hj
    rw [spaces j k]
    exact hj
  · intro req Λ ν hΛ hν
    obtain ⟨Y,hp,hc',c,β,hc,hβ,hY⟩ := hf req Λ ν hΛ hν
    refine ⟨Y,hp,hc',c,β,hc,hβ,?_⟩
    intro i
    obtain ⟨hi,hm,hp',hr,hrest⟩ := hY i
    refine ⟨hi,hm,hp',?_,hrest⟩
    intro p
    rw [spaces i p]
    exact hr p

end RitzPk.Completion.Public.CatalogV09
