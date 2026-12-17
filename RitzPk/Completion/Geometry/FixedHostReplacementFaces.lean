import RitzPk.Completion.Geometry.FixedHostReplacementMesh
import RitzPk.Completion.Public.AvailableHostFaceRestriction
import RitzMain.Geometry.SimplexFillingPurity

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedHost
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set MeasureTheory RitzMain.Geometry.OrderedRefinement
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem physicalFace_subset (M : MappedMesh D) (i : Fin M.n)
    (s : Finset (Fin (d+1))) : M.physicalFace i s⊆(M.T i).cell := by
  rintro _ ⟨x,hx,rfl⟩
  exact (M.T i).mapsForward (FixedChart.referenceFace_subset M i s hx)

theorem referenceFace_mono (M : MappedMesh D) (i : Fin M.n)
    {s t : Finset (Fin (d+1))} (hst : s⊆t) :
    M.referenceFace i s⊆M.referenceFace i t :=
  convexHull_mono (Set.image_mono hst)

@[simp] theorem referenceFace_empty (M : MappedMesh D) (i : Fin M.n) :
    M.referenceFace i ∅=∅ := by simp [MappedMesh.referenceFace]

@[simp] theorem physicalFace_empty (M : MappedMesh D) (i : Fin M.n) :
    M.physicalFace i ∅=∅ := by simp [MappedMesh.physicalFace]

theorem referenceFace_eq_of_physicalFace_eq (M : MappedMesh D) (i : Fin M.n)
    (s t : Finset (Fin (d+1))) (he : M.physicalFace i s=M.physicalFace i t) :
    M.referenceFace i s=M.referenceFace i t := by
  have hsub (a b : Finset (Fin (d+1)))
      (hab : M.physicalFace i a=M.physicalFace i b) :
      M.referenceFace i a⊆M.referenceFace i b := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := hab ▸ (show (M.T i).forward x∈M.physicalFace i a from ⟨x,hx,rfl⟩)
    have heq : y=x := FixedChart.forward_injOn M i
      (FixedChart.referenceFace_subset M i b hy)
      (FixedChart.referenceFace_subset M i a hx) hxy
    exact heq ▸ hy
  exact Subset.antisymm (hsub s t he) (hsub t s he.symm)

section Filling
variable (R : FixedRealization D) (host : Fin R.mesh.n)
  (N : BoundaryFittedMesh (referenceOpen R.mesh host))

@[simp] theorem exterior_referenceFace (i : Fin R.mesh.n) (hi : i≠host)
    (s : Finset (Fin (d+1))) :
    (mesh R host N).referenceFace (exteriorIndex R host N i hi) s=R.mesh.referenceFace i s := by
  simp only [MappedMesh.referenceFace,mesh,exteriorIndex,Equiv.symm_apply_apply,vertices]

@[simp] theorem exterior_physicalFace (i : Fin R.mesh.n) (hi : i≠host)
    (s : Finset (Fin (d+1))) :
    (mesh R host N).physicalFace (exteriorIndex R host N i hi) s=R.mesh.physicalFace i s := by
  simp only [MappedMesh.physicalFace,exterior_cell,exterior_referenceFace]

@[simp] theorem inserted_referenceFace (q : simplicialTopCells N.complex)
    (s : Finset (Fin (d+1))) :
    (mesh R host N).referenceFace (insertedIndex R host N q) s=
      convexHull ℝ (physicalTopCellBasis N.complex q '' (s : Set (Fin (d+1)))) := by
  simp only [MappedMesh.referenceFace,mesh,insertedIndex,Equiv.symm_apply_apply,vertices]

theorem inserted_physicalFace (q : simplicialTopCells N.complex)
    (s : Finset (Fin (d+1))) :
    (mesh R host N).physicalFace (insertedIndex R host N q) s=
      (R.mesh.T host).forward '' (mesh R host N).referenceFace (insertedIndex R host N q) s := by
  rw [MappedMesh.physicalFace,inserted_cell]
  rfl

theorem inserted_referenceFace_subset (q : simplicialTopCells N.complex)
    (s : Finset (Fin (d+1))) :
    (mesh R host N).referenceFace (insertedIndex R host N q) s⊆(R.mesh.T host).refCell :=
  (FixedChart.referenceFace_subset (mesh R host N) (insertedIndex R host N q) s).trans
    (by simpa only [inserted_cell,insertedCell,Host.restrictCell] using referenceCarrier_subset R host N q)

/-- Every actual reference vertex subface of an inserted simplex is
represented by its own complete finite vertex set in the new mesh. -/
theorem inserted_face_of_subset (q : simplicialTopCells N.complex)
    (f : Finset (E d)) (hf : f⊆q.val) :
    ∃ s : Finset (Fin (d+1)),
      (mesh R host N).referenceFace (insertedIndex R host N q) s=convexHull ℝ (f : Set (E d)) := by
  let s := Finset.univ.filter (fun i => physicalTopCellBasis N.complex q i∈f)
  refine ⟨s,?_⟩
  rw [inserted_referenceFace]
  congr 1
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (Finset.mem_filter.mp hi).2
  · intro hx
    have hxr : x∈range (physicalTopCellBasis N.complex q) := by
      rw [range_physicalTopCellBasis]
      exact hf hx
    obtain ⟨i,rfl⟩ := hxr
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hx⟩,rfl⟩

theorem original_boundary_face_mem
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex)
    (s : Finset (Fin (d+1))) (hsne : s.Nonempty) (hsproper : s≠Finset.univ) :
    s.image (FixedChart.referenceBasis R.mesh host)∈N.complex.faces := by
  apply hboundary
  apply (simplexBoundaryComplex_mem_faces _ _).mpr
  refine ⟨hsne.image _,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    change FixedChart.referenceBasis R.mesh host i ∈
      (basisCellVertices (FixedChart.referenceBasis R.mesh host) : Set (E d))
    rw [coe_basisCellVertices]
    exact mem_range_self i
  · intro he
    apply hsproper
    apply Finset.eq_univ_of_forall
    intro i
    have hi : FixedChart.referenceBasis R.mesh host i∈s.image (FixedChart.referenceBasis R.mesh host) := by
      rw [he]
      change FixedChart.referenceBasis R.mesh host i∈
        (basisCellVertices (FixedChart.referenceBasis R.mesh host) : Set (E d))
      rw [coe_basisCellVertices]
      exact mem_range_self i
    obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hi
    exact (FixedChart.referenceBasis R.mesh host).ind.injective hji ▸ hj

/-- Both ordered affine maps are inherited from the original pair and
restricted on their entire actual vertex subfaces. -/
theorem crossFaces
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex)
    (q : simplicialTopCells N.complex) (i : Fin R.mesh.n) (hi : i≠host) :
    ∃ u v, ∃ A B : E d →ᵃ[ℝ] E d,
      (insertedCell R host N q).cell ∩ (R.mesh.T i).cell=
        (mesh R host N).physicalFace (insertedIndex R host N q) u ∧
      (insertedCell R host N q).cell ∩ (R.mesh.T i).cell=R.mesh.physicalFace i v ∧
      BijOn A ((mesh R host N).referenceFace (insertedIndex R host N q) u)
        (R.mesh.referenceFace i v) ∧
      EqOn ((R.mesh.T i).forward ∘ A) (R.mesh.T host).forward
        ((mesh R host N).referenceFace (insertedIndex R host N q) u) ∧
      BijOn B (R.mesh.referenceFace i v)
        ((mesh R host N).referenceFace (insertedIndex R host N q) u) ∧
      EqOn ((R.mesh.T host).forward ∘ B) (R.mesh.T i).forward
        (R.mesh.referenceFace i v) := by
  obtain ⟨s,t,hs,ht⟩ := R.faceToFace host i hi.symm
  have hcross : (insertedCell R host N q).cell ∩ (R.mesh.T i).cell=
      (insertedCell R host N q).cell ∩ R.mesh.physicalFace host s := by
    ext x
    constructor
    · rintro ⟨hxq,hxi⟩
      exact ⟨hxq,hs ▸ ⟨insertedCell_subset R host N q hxq,hxi⟩⟩
    · rintro ⟨hxq,hxs⟩
      exact ⟨hxq,(hs.symm ▸ hxs).2⟩
  by_cases hsne : s.Nonempty
  · have hsproper : s≠Finset.univ := by
      intro he
      rw [he,FixedChart.physicalFace_univ] at hs
      obtain ⟨x,hx⟩ := referenceOpen_nonempty R.mesh host
      have hxi : (R.mesh.T host).forward x∈(R.mesh.T i).cell :=
        (hs.symm ▸ (R.mesh.T host).mapsForward (interior_subset hx)).2
      exact FixedChart.referenceInterior_misses_other R.mesh R.faceToFace host i hi.symm hx hxi
    let b := FixedChart.referenceBasis R.mesh host
    let f : Finset (E d) := s.image b
    have hfN : f∈N.complex.faces := original_boundary_face_mem R host N hboundary s hsne hsproper
    let g : Finset (E d) := q.val ∩ f
    let sub : Finset (Fin (d+1)) := s.filter (fun j => b j∈q.val)
    have hsub : sub⊆s := Finset.filter_subset _ _
    have hg : g=sub.image b := by
      ext x
      constructor
      · intro hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
        exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr
          ⟨hj,(Finset.mem_inter.mp hx).1⟩,rfl⟩
      · intro hx
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hj).2,
          Finset.mem_image.mpr ⟨j,(Finset.mem_filter.mp hj).1,rfl⟩⟩
    have hGhost : convexHull ℝ (g : Set (E d))=R.mesh.referenceFace host sub := by
      rw [hg]
      simp only [Finset.coe_image,b,FixedChart.referenceBasis,MappedMesh.referenceFace]
      rfl
    have hGref : simplicialTopCellHull N.complex q ∩ R.mesh.referenceFace host s=
        convexHull ℝ (g : Set (E d)) := by
      have hf : R.mesh.referenceFace host s=convexHull ℝ (f : Set (E d)) := by
        simp only [f,b,Finset.coe_image,MappedMesh.referenceFace,FixedChart.referenceBasis]
        rfl
      rw [hf]
      simpa only [simplicialTopCellHull,g,Finset.coe_inter] using
        N.complex.convexHull_inter_convexHull q.property.1 hfN
    have hGcross : (insertedCell R host N q).cell ∩ (R.mesh.T i).cell=
        (R.mesh.T host).forward '' convexHull ℝ (g : Set (E d)) := by
      rw [hcross]
      change ((R.mesh.T host).forward '' simplicialTopCellHull N.complex q) ∩
        ((R.mesh.T host).forward '' R.mesh.referenceFace host s)=_
      rw [← Host.chart_image_inter (R.mesh.T host) (referenceCarrier_subset R host N q)
        (FixedChart.referenceFace_subset R.mesh host s),hGref]
    obtain ⟨u,hu⟩ := inserted_face_of_subset R host N q g Finset.inter_subset_left
    obtain ⟨A,hA₀,hmap⟩ := R.compatible host i hi.symm s t hs.symm ht.symm
    obtain ⟨v,hvt,hAv⟩ := Public.AvailableHost.affine_face_subface
      (FixedChart.referenceBasis R.mesh host) (FixedChart.referenceBasis R.mesh i)
      s t A hA₀ sub hsub
    change BijOn A (R.mesh.referenceFace host sub) (R.mesh.referenceFace i v) at hAv
    have hA : BijOn A (convexHull ℝ (g : Set (E d))) (R.mesh.referenceFace i v) := by
      rw [hGhost]
      exact hAv
    have hAmap : EqOn ((R.mesh.T i).forward ∘ A) (R.mesh.T host).forward
        (convexHull ℝ (g : Set (E d))) := by
      intro x hx
      exact hmap (referenceFace_mono R.mesh host hsub (hGhost ▸ hx))
    have hOldface : R.mesh.physicalFace i v=
        (R.mesh.T host).forward '' convexHull ℝ (g : Set (E d)) := by
      apply Subset.antisymm
      · rintro _ ⟨y,hy,rfl⟩
        obtain ⟨x,hx,hxy⟩ := hA.surjOn hy
        exact ⟨x,hx,(hAmap hx).symm.trans (congrArg (R.mesh.T i).forward hxy)⟩
      · rintro _ ⟨x,hx,rfl⟩
        exact ⟨A x,hA.mapsTo hx,hAmap hx⟩
    obtain ⟨B,hB₀,hrev⟩ := R.compatible i host hi t s
      (by simpa only [inter_comm] using ht.symm) (by simpa only [inter_comm] using hs.symm)
    have hBA : ∀ x∈convexHull ℝ (g : Set (E d)),B (A x)=x := by
      intro x hx
      have hAx := referenceFace_mono R.mesh i hvt (hA.mapsTo hx)
      apply FixedChart.forward_injOn R.mesh host
        (FixedChart.referenceFace_subset R.mesh host s (hB₀.mapsTo hAx))
        (FixedChart.referenceFace_subset R.mesh host sub (hGhost ▸ hx))
      exact (hrev hAx).trans (hAmap hx)
    have hB : BijOn B (R.mesh.referenceFace i v) (convexHull ℝ (g : Set (E d))) := by
      refine ⟨?_,hB₀.injOn.mono (referenceFace_mono R.mesh i hvt),?_⟩
      · intro y hy
        obtain ⟨x,hx,hxy⟩ := hA.surjOn hy
        rw [← hxy,hBA x hx]
        exact hx
      · intro x hx
        exact ⟨A x,hA.mapsTo hx,hBA x hx⟩
    have hBmap : EqOn ((R.mesh.T host).forward ∘ B) (R.mesh.T i).forward
        (R.mesh.referenceFace i v) := by
      intro y hy
      exact hrev (referenceFace_mono R.mesh i hvt hy)
    refine ⟨u,v,A,B,?_,hGcross.trans hOldface.symm,?_,?_,?_,hBmap⟩
    · rw [inserted_physicalFace,hu]
      exact hGcross
    · rw [hu]
      exact hA
    · rw [hu]
      exact hAmap
    · rw [hu]
      exact hB
  · have hs0 := Finset.not_nonempty_iff_eq_empty.mp hsne
    have hempty : (insertedCell R host N q).cell ∩ (R.mesh.T i).cell=∅ := by
      rw [hcross,hs0,physicalFace_empty,inter_empty]
    refine ⟨∅,∅,AffineMap.id ℝ (E d),AffineMap.id ℝ (E d),?_,?_,?_,?_,?_,?_⟩
    · rw [hempty,physicalFace_empty]
    · rw [hempty,physicalFace_empty]
    · rw [referenceFace_empty,referenceFace_empty]
      exact ⟨fun _ hx => hx.elim,fun _ hx => hx.elim,fun _ hx => hx.elim⟩
    · rw [referenceFace_empty]
      exact fun _ hx => hx.elim
    · rw [referenceFace_empty,referenceFace_empty]
      exact ⟨fun _ hx => hx.elim,fun _ hx => hx.elim,fun _ hx => hx.elim⟩
    · rw [referenceFace_empty]
      exact fun _ hx => hx.elim

/-- The actual two inserted carriers meet in the image of their common
reference vertex subface under the one unchanged host chart. -/
theorem inserted_inter_faces (q r : simplicialTopCells N.complex) :
    ∃ s t,
      (insertedCell R host N q).cell ∩ (insertedCell R host N r).cell=
        (mesh R host N).physicalFace (insertedIndex R host N q) s ∧
      (insertedCell R host N q).cell ∩ (insertedCell R host N r).cell=
        (mesh R host N).physicalFace (insertedIndex R host N r) t := by
  let f : Finset (E d) := q.val ∩ r.val
  obtain ⟨s,hs⟩ := inserted_face_of_subset R host N q f Finset.inter_subset_left
  obtain ⟨t,ht⟩ := inserted_face_of_subset R host N r f Finset.inter_subset_right
  have href : simplicialTopCellHull N.complex q ∩ simplicialTopCellHull N.complex r=
      convexHull ℝ (f : Set (E d)) := by
    simpa only [simplicialTopCellHull,f,Finset.coe_inter] using
      N.complex.convexHull_inter_convexHull q.property.1 r.property.1
  have hinter : (insertedCell R host N q).cell ∩ (insertedCell R host N r).cell=
      (R.mesh.T host).forward '' convexHull ℝ (f : Set (E d)) := by
    change ((R.mesh.T host).forward '' simplicialTopCellHull N.complex q) ∩
      ((R.mesh.T host).forward '' simplicialTopCellHull N.complex r)=_
    rw [← Host.chart_image_inter (R.mesh.T host) (referenceCarrier_subset R host N q)
      (referenceCarrier_subset R host N r),href]
  refine ⟨s,t,?_,?_⟩
  · rw [inserted_physicalFace,hs]
    exact hinter
  · rw [inserted_physicalFace,ht]
    exact hinter

theorem faceToFace
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex) :
    (mesh R host N).FaceToFace := by
  intro j l hjl
  rcases index_cases R host N j with ⟨i,hi,rfl⟩ | ⟨q,rfl⟩
  · rcases index_cases R host N l with ⟨a,ha,rfl⟩ | ⟨r,rfl⟩
    · have hia : i≠a := by
        intro he
        subst a
        exact hjl rfl
      obtain ⟨s,t,hs,ht⟩ := R.faceToFace i a hia
      refine ⟨s,t,?_,?_⟩
      · simpa only [exterior_cell,exterior_physicalFace] using hs
      · simpa only [exterior_cell,exterior_physicalFace] using ht
    · obtain ⟨u,v,A,B,hu,hv,_⟩ := crossFaces R host N hboundary r i hi
      refine ⟨v,u,?_,?_⟩
      · simpa only [exterior_cell,inserted_cell,exterior_physicalFace,inter_comm] using hv
      · simpa only [exterior_cell,inserted_cell,inter_comm] using hu
  · rcases index_cases R host N l with ⟨i,hi,rfl⟩ | ⟨r,rfl⟩
    · obtain ⟨u,v,A,B,hu,hv,_⟩ := crossFaces R host N hboundary q i hi
      refine ⟨u,v,?_,?_⟩
      · simpa only [exterior_cell,inserted_cell] using hu
      · simpa only [exterior_cell,inserted_cell,exterior_physicalFace] using hv
    · simpa only [inserted_cell] using inserted_inter_faces R host N q r

/-- Equality of physical faces from the same original host chart forces
equality of their actual reference carriers, even on different subcells. -/
theorem inserted_referenceFaces_eq (q r : simplicialTopCells N.complex)
    (s t : Finset (Fin (d+1)))
    (he : (mesh R host N).physicalFace (insertedIndex R host N q) s=
      (mesh R host N).physicalFace (insertedIndex R host N r) t) :
    (mesh R host N).referenceFace (insertedIndex R host N q) s=
      (mesh R host N).referenceFace (insertedIndex R host N r) t := by
  rw [inserted_physicalFace,inserted_physicalFace] at he
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := he ▸ mem_image_of_mem (R.mesh.T host).forward hx
    have hyx := FixedChart.forward_injOn R.mesh host
      (inserted_referenceFace_subset R host N r t hy)
      (inserted_referenceFace_subset R host N q s hx) hxy
    exact hyx ▸ hy
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := he.symm ▸ mem_image_of_mem (R.mesh.T host).forward hy
    have hxy' := FixedChart.forward_injOn R.mesh host
      (inserted_referenceFace_subset R host N q s hx)
      (inserted_referenceFace_subset R host N r t hy) hxy
    exact hxy' ▸ hx

/-- Complete reference-face maps for arbitrary chosen representations
of every actual new common physical face. -/
theorem compatibleMaps
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex) :
    (mesh R host N).CompatibleMaps := by
  intro j l hjl s t hs ht
  rcases index_cases R host N j with ⟨i,hi,rfl⟩ | ⟨q,rfl⟩
  · rcases index_cases R host N l with ⟨a,ha,rfl⟩ | ⟨q,rfl⟩
    · have hia : i≠a := by
        intro he
        subst a
        exact hjl rfl
      obtain ⟨A,hA,hmap⟩ := R.compatible i a hia s t
        (by simpa only [exterior_physicalFace,exterior_cell] using hs)
        (by simpa only [exterior_physicalFace,exterior_cell] using ht)
      refine ⟨A,?_,?_⟩
      · simpa only [exterior_referenceFace] using hA
      · simpa only [exterior_referenceFace,exterior_cell] using hmap
    · obtain ⟨u,v,A,B,hu,hv,hA,hAmap,hB,hBmap⟩ := crossFaces R host N hboundary q i hi
      have hs' : R.mesh.physicalFace i s=(insertedCell R host N q).cell ∩ (R.mesh.T i).cell := by
        simpa only [exterior_physicalFace,exterior_cell,inserted_cell,inter_comm] using hs
      have hOld := referenceFace_eq_of_physicalFace_eq R.mesh i s v (hs'.trans hv)
      have hNew := referenceFace_eq_of_physicalFace_eq (mesh R host N)
        (insertedIndex R host N q) t u
        (ht.trans (by simpa only [exterior_cell,inserted_cell,inter_comm] using hu))
      refine ⟨B,?_,?_⟩
      · rw [exterior_referenceFace,hOld,hNew]
        exact hB
      · simpa only [exterior_cell,inserted_cell,exterior_referenceFace,hOld,
          insertedCell,Host.restrictCell] using hBmap
  · rcases index_cases R host N l with ⟨i,hi,rfl⟩ | ⟨r,rfl⟩
    · obtain ⟨u,v,A,B,hu,hv,hA,hAmap,hB,hBmap⟩ := crossFaces R host N hboundary q i hi
      have ht' : R.mesh.physicalFace i t=(insertedCell R host N q).cell ∩ (R.mesh.T i).cell := by
        simpa only [exterior_physicalFace,exterior_cell,inserted_cell] using ht
      have hOld := referenceFace_eq_of_physicalFace_eq R.mesh i t v (ht'.trans hv)
      have hNew := referenceFace_eq_of_physicalFace_eq (mesh R host N)
        (insertedIndex R host N q) s u
        (hs.trans (by simpa only [exterior_cell,inserted_cell] using hu))
      refine ⟨A,?_,?_⟩
      · rw [exterior_referenceFace,hNew,hOld]
        exact hA
      · simpa only [exterior_cell,inserted_cell,hNew,insertedCell,Host.restrictCell] using hAmap
    · have hRef := inserted_referenceFaces_eq R host N q r s t (hs.trans ht.symm)
      refine ⟨AffineMap.id ℝ (E d),?_,?_⟩
      · exact ⟨fun _ hx => hRef ▸ hx,fun _ _ _ _ he => he,
          fun x hx => ⟨x,hRef.symm ▸ hx,rfl⟩⟩
      · rw [inserted_cell,inserted_cell]
        exact fun _ _ => rfl

end Filling
end RitzPk.Completion.Geometry.FixedHost
