import RitzPk.Completion.Public.PolynomialPhysicalMesh

/-! Conjugate the original whole-face transitions. Only the normalizing
equivalences have to be invertible off the faces. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry FullMappedNodal Set Metric MeasureTheory
open scoped Classical NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {U : FixedRealization Ω}

namespace Motion
variable {K : ℝ≥0} (X : Motion U q K)

theorem raw_face (i : Fin U.mesh.n) (s : Finset (Fin (d+1))) :
    X.raw.physicalFace i s = X.home '' U.mesh.physicalFace i s := by
  rw [MappedMesh.physicalFace, MappedMesh.physicalFace, image_image]
  exact Set.image_congr (fun _ hx => X.chart i (CompatibleNodal.referenceFace_subset U.mesh i s hx))

theorem frontier_eq :
    X.home '' frontier (Ω : Set (E d)) = frontier (X.domain : Set (E d)) :=
  X.home.image_frontier _

def rawRealization [NeZero K] : FixedRealization X.domain where
  mesh := X.raw
  faceToFace := by
    intro i j hij
    obtain ⟨s,t,hs,ht⟩ := U.faceToFace i j hij
    refine ⟨s,t,?_,?_⟩
    · rw [X.raw_face, ← hs, image_inter X.home.injective]
      rfl
    · rw [X.raw_face, ← ht, image_inter X.home.injective]
      rfl
  compatible := by
    intro i j hij s t hs ht
    have hc : (X.raw.T i).cell ∩ (X.raw.T j).cell =
        X.home '' ((U.mesh.T i).cell ∩ (U.mesh.T j).cell) := by
      rw [image_inter X.home.injective]
      rfl
    rw [X.raw_face, hc] at hs ht
    obtain ⟨A,hA,he⟩ := U.compatible i j hij s t
      (X.home.injective.image_injective hs) (X.home.injective.image_injective ht)
    refine ⟨A,hA,?_⟩
    intro x hx
    change poly U.mesh q j (A x) = poly U.mesh q i x
    rw [X.chart j (CompatibleNodal.referenceFace_subset U.mesh j t (hA.mapsTo hx)),
      X.chart i (CompatibleNodal.referenceFace_subset U.mesh i s hx)]
    exact congrArg X.home (he hx)
  boundaryFitted := by
    intro y hy
    rw [← X.frontier_eq] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨i,s,hxi,hs⟩ := U.boundaryFitted x hx
    refine ⟨i,s,?_,?_⟩
    · rw [X.raw_face]
      exact mem_image_of_mem X.home hxi
    · rw [X.raw_face, ← X.frontier_eq]
      exact image_mono hs
  chartBound i := (K:ℝ) * U.chartBound i
  chartBiLipschitz i := X.tile_bound i (U.chartBiLipschitz i)

end Motion

def toRaw (M : MappedMesh Ω) (i : Fin M.n) : E d ≃ᵃ[ℝ] E d :=
  AffineSimplexNormalization.basisEquiv (FixedGrid.canonicalBasis d)
    (CompatibleNodal.referenceBasis M i)

theorem change_hull (M : MappedMesh Ω) (i : Fin M.n) :
    toRaw M i '' affineBasisHull (FixedGrid.canonicalBasis d) = (M.T i).refCell :=
  (AffineSimplexNormalization.basisEquiv_image _ _).trans (CompatibleNodal.referenceBasis_hull M i)

def normal (M : MappedMesh Ω) : MappedMesh Ω where
  n := M.n
  nPos := M.nPos
  bounded := M.bounded
  T i := Host.reparametrizeCell (M.T i) (toRaw M i)
  vertices _ := FixedGrid.canonicalBasis d
  independent _ := (FixedGrid.canonicalBasis d).ind
  refSimplex := by
    intro i
    change (toRaw M i).symm '' (M.T i).refCell = affineBasisHull (FixedGrid.canonicalBasis d)
    rw [← change_hull, image_image]
    simp only [AffineEquiv.symm_apply_apply, image_id']
  interiorsFit := M.interiorsFit
  interiorsNonempty := M.interiorsNonempty
  cover := M.cover
  aeDisjoint := M.aeDisjoint

theorem change_face (M : MappedMesh Ω) (i : Fin M.n) (s : Finset (Fin (d+1))) :
    toRaw M i '' (normal M).referenceFace i s = M.referenceFace i s := by
  change (toRaw M i).toAffineMap '' convexHull ℝ
    (FixedGrid.canonicalBasis d '' (s : Set (Fin (d+1)))) =
      convexHull ℝ (M.vertices i '' (s : Set (Fin (d+1))))
  rw [(toRaw M i).toAffineMap.image_convexHull, image_image]
  have hv : (toRaw M i).toAffineMap ∘ FixedGrid.canonicalBasis d = M.vertices i :=
    funext fun v => AffineSimplexNormalization.basisEquiv_vertex _ _ v
  simp only [Function.comp_def] at hv
  rw [hv]

theorem change_bij (M : MappedMesh Ω) (i : Fin M.n) (s : Finset (Fin (d+1))) :
    BijOn (toRaw M i) ((normal M).referenceFace i s) (M.referenceFace i s) := by
  rw [← change_face M i s]
  exact ⟨fun x hx => mem_image_of_mem _ hx, (toRaw M i).injective.injOn, fun _ hx => hx⟩

theorem normal_face (M : MappedMesh Ω) (i : Fin M.n) (s : Finset (Fin (d+1))) :
    (normal M).physicalFace i s = M.physicalFace i s := by
  rw [MappedMesh.physicalFace, MappedMesh.physicalFace, ← change_face M i s, image_image]
  rfl

theorem conformity (R : FixedRealization Ω) :
    (normal R.mesh).FaceToFace ∧ (normal R.mesh).CompatibleMaps ∧ (normal R.mesh).BoundaryFitted := by
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    obtain ⟨s,t,hs,ht⟩ := R.faceToFace i j hij
    exact ⟨s,t,hs.trans (normal_face _ _ _).symm,ht.trans (normal_face _ _ _).symm⟩
  · intro i j hij s t hs ht
    rw [normal_face] at hs ht
    obtain ⟨B,hB,hmap⟩ := R.compatible i j hij s t hs ht
    let A := toRaw R.mesh i
    let C := toRaw R.mesh j
    let e := C.symm.toAffineMap.comp (B.comp A.toAffineMap)
    have hA := change_bij R.mesh i s
    have hC := change_bij R.mesh j t
    have hCback : MapsTo C.symm (R.mesh.referenceFace j t) ((normal R.mesh).referenceFace j t) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := hC.surjOn hx
      simpa only [C, AffineEquiv.symm_apply_apply] using hy
    refine ⟨e,⟨?_,?_,?_⟩,?_⟩
    · intro x hx
      exact hCback (hB.mapsTo (hA.mapsTo hx))
    · intro x hx y hy hxy
      apply A.injective
      apply hB.injOn (hA.mapsTo hx) (hA.mapsTo hy)
      exact C.symm.injective hxy
    · intro y hy
      obtain ⟨z,hz,hzy⟩ := hB.surjOn (hC.mapsTo hy)
      obtain ⟨x,hx,hxz⟩ := hA.surjOn hz
      refine ⟨x,hx,?_⟩
      change C.symm (B (A x)) = y
      rw [hxz,hzy,C.symm_apply_apply]
    · intro x hx
      change (R.mesh.T j).forward (C (C.symm (B (A x)))) = (R.mesh.T i).forward (A x)
      rw [C.apply_symm_apply]
      exact hmap (hA.mapsTo hx)
  · intro x hx
    obtain ⟨i,s,hxi,hs⟩ := R.boundaryFitted x hx
    refine ⟨i,s,?_,?_⟩
    · rw [normal_face]
      exact hxi
    · rw [normal_face]
      exact hs

namespace Motion
variable {K : ℝ≥0} (X : Motion U q K)

theorem degree : (normal X.raw).PolynomialGeometry q := by
  intro i t
  have he : (fun x => ((normal X.raw).T i).forward x t) =
      (referencePiece U.mesh q (fun y => y t) i).val ∘ (toRaw X.raw i).toAffineMap :=
    funext fun x => poly_apply U.mesh q i _ t
  rw [he]
  exact totalDegree_comp_affine (referencePiece U.mesh q (fun y => y t) i).property _

theorem smooth (i : Fin U.mesh.n) :
    ContDiff ℝ ⊤ ((normal X.raw).T i).forward := by
  let F := ((normal X.raw).T i).forward
  have he : F = fun x => ∑ t : Fin d, F x t • EuclideanSpace.basisFun (Fin d) ℝ t := by
    funext x
    ext t
    simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply]
  change ContDiff ℝ ⊤ F
  rw [he]
  exact ContDiff.sum fun t _ => (PolynomialNodal.top_polynomial (X.degree i t)).smul contDiff_const

theorem retained (i : Fin U.mesh.n) (hi : U.mesh.WholeMapAffine i) :
    ((normal X.raw).T i).cell = (U.mesh.T i).cell ∧ (normal X.raw).WholeMapAffine i := by
  constructor
  · change X.home '' (U.mesh.T i).cell = (U.mesh.T i).cell
    rw [Set.image_congr (X.fixed i hi), Set.image_id]
  · obtain ⟨A,ha⟩ := hi
    refine ⟨A.comp (toRaw X.raw i).toAffineMap,?_⟩
    intro x _
    change poly U.mesh q i (toRaw X.raw i x) = A (toRaw X.raw i x)
    rw [poly_affine U.mesh X.positive i A ha]

end Motion
end RitzPk.Completion.Public.PolynomialHistory.NodalImage
