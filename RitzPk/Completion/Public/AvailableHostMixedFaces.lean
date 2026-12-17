import RitzPk.Completion.Public.AvailableHostMixedGeometry
import RitzPk.Completion.Public.AvailableHostFaceRestriction

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.AvailableHost
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set MeasureTheory
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem mixed_referenceFace_subset (M : MappedMesh D) (i : Fin M.n)
    (s : Finset (Fin (d+1))) : M.referenceFace i s⊆(M.T i).refCell := by
  rw [M.refSimplex i]
  apply convexHull_mono
  rintro _ ⟨j,hj,rfl⟩
  exact mem_range_self j

theorem mixed_physicalFace_subset (M : MappedMesh D) (i : Fin M.n)
    (s : Finset (Fin (d+1))) : M.physicalFace i s⊆(M.T i).cell := by
  rintro _ ⟨x,hx,rfl⟩
  exact (M.T i).mapsForward (mixed_referenceFace_subset M i s hx)

theorem mixed_referenceFace_mono (M : MappedMesh D) (i : Fin M.n)
    {s t : Finset (Fin (d+1))} (hst : s⊆t) : M.referenceFace i s⊆M.referenceFace i t :=
  convexHull_mono (Set.image_mono hst)

@[simp] theorem mixed_referenceFace_empty (M : MappedMesh D) (i : Fin M.n) :
    M.referenceFace i ∅=∅ := by simp [MappedMesh.referenceFace]

@[simp] theorem mixed_physicalFace_empty (M : MappedMesh D) (i : Fin M.n) :
    M.physicalFace i ∅=∅ := by simp [MappedMesh.physicalFace]

/-- One original chart is injective on its whole reference cell, hence
its physical face set determines its full reference face set. -/
theorem mixed_referenceFace_eq_of_physicalFace_eq (M : MappedMesh D) (i : Fin M.n)
    (s t : Finset (Fin (d+1))) (he : M.physicalFace i s=M.physicalFace i t) :
    M.referenceFace i s=M.referenceFace i t := by
  have hsub (a b : Finset (Fin (d+1)))
      (hab : M.physicalFace i a=M.physicalFace i b) :
      M.referenceFace i a⊆M.referenceFace i b := by
    intro x hx
    have hf : (M.T i).forward x ∈ M.physicalFace i b := hab ▸ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := hf
    have hleft := congrArg (M.T i).inverse hxy
    rw [(M.T i).leftInverse (mixed_referenceFace_subset M i b hy),
      (M.T i).leftInverse (mixed_referenceFace_subset M i a hx)] at hleft
    exact hleft ▸ hy
  exact Set.Subset.antisymm (hsub s t he) (hsub t s he.symm)

theorem mixed_chart_face_inverse (M : MappedMesh D) (host : Fin M.n)
    (haffine : M.WholeMapAffine host) (s : Finset (Fin (d+1))) :
    BijOn (chartEquiv M host haffine).symm (M.physicalFace host s) (M.referenceFace host s) := by
  refine ⟨?_,(chartEquiv M host haffine).symm.injective.injOn,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [chartEquiv_forward M host haffine (mixed_referenceFace_subset M host s hx),
      (chartEquiv M host haffine).symm_apply_apply]
    exact hx
  · intro x hx
    refine ⟨(M.T host).forward x,⟨x,hx,rfl⟩,?_⟩
    rw [chartEquiv_forward M host haffine (mixed_referenceFace_subset M host s hx),
      (chartEquiv M host haffine).symm_apply_apply]

section Mixed
variable (M : MappedMesh D) (host : Fin M.n)
  (N : BoundaryFittedMesh (hostOpen M host)) (haffine : M.WholeMapAffine host)

@[simp] theorem mixedExterior_referenceFace (i : Fin M.n) (hi : i≠host)
    (s : Finset (Fin (d+1))) :
    (mixedMesh M host N haffine).referenceFace (mixedExteriorIndex M host N haffine i hi) s=
      M.referenceFace i s := by
  simp only [MappedMesh.referenceFace,mixedMesh,mixedExteriorIndex,
    Equiv.symm_apply_apply,mixedVertices]

@[simp] theorem mixedInserted_referenceFace (s : simplicialTopCells N.complex)
    (t : Finset (Fin (d+1))) :
    (mixedMesh M host N haffine).referenceFace (mixedInsertedIndex M host N haffine s) t=
      convexHull ℝ (physicalTopCellBasis N.complex s '' (t : Set (Fin (d+1)))) := by
  simp only [MappedMesh.referenceFace,mixedMesh,mixedInsertedIndex,
    Equiv.symm_apply_apply,mixedVertices]

theorem mixedInserted_face_eq_referenceFace (s : simplicialTopCells N.complex)
    (t : Finset (Fin (d+1))) :
    (mixedMesh M host N haffine).physicalFace (mixedInsertedIndex M host N haffine s) t=
      (mixedMesh M host N haffine).referenceFace (mixedInsertedIndex M host N haffine s) t := by
  rw [mixedInserted_physicalFace,mixedInserted_referenceFace]

/-- The actual common face needs only the two ordered affine face maps
for this host and this exterior cell. No other old pair enters the proof.
This factorization preserves the global compatible-map wrapper below. -/
theorem mixedCrossFaces_of_pair (hface : M.FaceToFace)
    (htrace : restrictComplex N.complex (frontier (M.T host).cell)=
      simplexBoundaryComplex (physicalBasis M host haffine))
    (q : simplicialTopCells N.complex) (i : Fin M.n) (hi : i≠host)
    (hforward : ∀ s t,
      M.physicalFace host s=(M.T host).cell ∩ (M.T i).cell →
      M.physicalFace i t=(M.T host).cell ∩ (M.T i).cell →
      ∃ A : E d →ᵃ[ℝ] E d,
        BijOn A (M.referenceFace host s) (M.referenceFace i t) ∧
        EqOn ((M.T i).forward ∘ A) (M.T host).forward (M.referenceFace host s))
    (hbackward : ∀ s t,
      M.physicalFace i s=(M.T i).cell ∩ (M.T host).cell →
      M.physicalFace host t=(M.T i).cell ∩ (M.T host).cell →
      ∃ A : E d →ᵃ[ℝ] E d,
        BijOn A (M.referenceFace i s) (M.referenceFace host t) ∧
        EqOn ((M.T host).forward ∘ A) (M.T i).forward (M.referenceFace i s)) :
    ∃ u v, ∃ A B : E d →ᵃ[ℝ] E d,
      simplicialTopCellHull N.complex q ∩ (M.T i).cell=
        (mixedMesh M host N haffine).physicalFace (mixedInsertedIndex M host N haffine q) u ∧
      simplicialTopCellHull N.complex q ∩ (M.T i).cell=M.physicalFace i v ∧
      BijOn A ((mixedMesh M host N haffine).referenceFace
        (mixedInsertedIndex M host N haffine q) u) (M.referenceFace i v) ∧
      EqOn ((M.T i).forward ∘ A) id ((mixedMesh M host N haffine).referenceFace
        (mixedInsertedIndex M host N haffine q) u) ∧
      BijOn B (M.referenceFace i v) ((mixedMesh M host N haffine).referenceFace
        (mixedInsertedIndex M host N haffine q) u) ∧
      EqOn B (M.T i).forward (M.referenceFace i v) := by
  obtain ⟨s,t,hs,ht⟩ := hface host i hi.symm
  have hcross : simplicialTopCellHull N.complex q ∩ (M.T i).cell=
      simplicialTopCellHull N.complex q ∩ M.physicalFace host s := by
    ext x
    constructor
    · rintro ⟨hxq,hxi⟩
      exact ⟨hxq,hs ▸ ⟨fillingCell_subset_host M host N haffine q hxq,hxi⟩⟩
    · rintro ⟨hxq,hxs⟩
      exact ⟨hxq,(hs.symm ▸ hxs).2⟩
  by_cases hsne : s.Nonempty
  · have hsproper : s≠Finset.univ := by
      intro hsall
      have hwhole : M.physicalFace host s=(M.T host).cell := by
        rw [← physicalBasis_face M host haffine s,hsall,Finset.coe_univ,Set.image_univ]
        exact physicalBasis_hull M host haffine
      obtain ⟨x,hx⟩ := M.interiorsNonempty host
      have hxi : x ∈ (M.T i).cell := (hs.symm ▸ (hwhole.symm ▸ interior_subset hx)).2
      exact Set.disjoint_left.mp (exterior_disjoint_hostOpen M host haffine hface i hi) hxi hx
    let b := physicalBasis M host haffine
    let f : Finset (E d) := s.image b
    have hfN : f ∈ N.complex.faces := by
      have hfb : f ∈ (simplexBoundaryComplex b).faces := by
        apply (simplexBoundaryComplex_mem_faces b f).mpr
        refine ⟨hsne.image b,?_,?_⟩
        · intro x hx
          obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
          change b j ∈ (basisCellVertices b : Set (E d))
          rw [coe_basisCellVertices]
          exact mem_range_self j
        · intro he
          apply hsproper
          apply Finset.eq_univ_of_forall
          intro j
          have hj : b j ∈ f := by
            rw [he]
            change b j ∈ (basisCellVertices b : Set (E d))
            rw [coe_basisCellVertices]
            exact mem_range_self j
          obtain ⟨l,hl,hlj⟩ := Finset.mem_image.mp hj
          exact b.ind.injective hlj ▸ hl
      have hf : f ∈ (restrictComplex N.complex (frontier (M.T host).cell)).faces := by
        rw [htrace]
        exact hfb
      exact hf.1
    let g : Finset (E d) := q.val ∩ f
    let sub : Finset (Fin (d+1)) := s.filter (fun j => b j ∈ q.val)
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
    have hGhost : convexHull ℝ (g : Set (E d))=M.physicalFace host sub := by
      rw [hg]
      simpa only [Finset.coe_image,b] using physicalBasis_face M host haffine sub
    have hGcross : simplicialTopCellHull N.complex q ∩ (M.T i).cell=
        convexHull ℝ (g : Set (E d)) := by
      rw [hcross,← physicalBasis_face M host haffine s]
      have hf : convexHull ℝ (b '' (s : Set (Fin (d+1))))=convexHull ℝ (f : Set (E d)) := by
        simp only [f,Finset.coe_image]
      rw [hf]
      simpa only [simplicialTopCellHull,g,Finset.coe_inter] using
        N.complex.convexHull_inter_convexHull q.property.1 hfN
    obtain ⟨u,hu⟩ := mixedInserted_face_of_subset M host N haffine q g Finset.inter_subset_left
    have hnewref : (mixedMesh M host N haffine).referenceFace
        (mixedInsertedIndex M host N haffine q) u=convexHull ℝ (g : Set (E d)) :=
      (mixedInserted_face_eq_referenceFace M host N haffine q u).symm.trans hu
    obtain ⟨A₀,hA₀,hmap⟩ := hforward s t hs.symm ht.symm
    obtain ⟨v,hvt,hAv⟩ := affine_face_subface (referenceBasis M host) (referenceBasis M i)
      s t A₀ hA₀ sub hsub
    change BijOn A₀ (M.referenceFace host sub) (M.referenceFace i v) at hAv
    let A : E d →ᵃ[ℝ] E d := A₀.comp (chartEquiv M host haffine).symm.toAffineMap
    have hhost := mixed_chart_face_inverse M host haffine sub
    have hA : BijOn A (convexHull ℝ (g : Set (E d))) (M.referenceFace i v) := by
      rw [hGhost]
      exact hAv.comp hhost
    have hAmap : EqOn ((M.T i).forward ∘ A) id (convexHull ℝ (g : Set (E d))) := by
      intro x hx
      have hxface : x ∈ M.physicalFace host sub := hGhost ▸ hx
      have hy := mixed_referenceFace_mono M host hsub (hhost.mapsTo hxface)
      change (M.T i).forward (A₀ ((chartEquiv M host haffine).symm x))=x
      have heq := hmap hy
      dsimp only [Function.comp_apply] at heq
      erw [heq]
      have hxhost := mixed_physicalFace_subset M host sub hxface
      rw [← chartEquiv_inverse M host haffine hxhost]
      exact (M.T host).rightInverse hxhost
    have hOldface : M.physicalFace i v=convexHull ℝ (g : Set (E d)) := by
      apply Set.Subset.antisymm
      · rintro _ ⟨y,hy,rfl⟩
        obtain ⟨x,hx,hxy⟩ := hA.surjOn hy
        have heq : (M.T i).forward (A x) = x := hAmap hx
        rw [← hxy, heq]
        exact hx
      · intro x hx
        exact ⟨A x,hA.mapsTo hx,hAmap hx⟩
    obtain ⟨B₀,hB₀,hrev⟩ := hbackward t s
      (by simpa only [inter_comm] using ht.symm) (by simpa only [inter_comm] using hs.symm)
    let B : E d →ᵃ[ℝ] E d := (chartEquiv M host haffine).toAffineMap.comp B₀
    have hBmap : EqOn B (M.T i).forward (M.referenceFace i v) := by
      intro y hy
      have hyt := mixed_referenceFace_mono M i hvt hy
      have hBs := hB₀.mapsTo hyt
      change chartEquiv M host haffine (B₀ y)=(M.T i).forward y
      rw [← chartEquiv_forward M host haffine (mixed_referenceFace_subset M host s hBs)]
      exact hrev hyt
    have hB : BijOn B (M.referenceFace i v) (convexHull ℝ (g : Set (E d))) := by
      refine ⟨?_,?_,?_⟩
      · intro y hy
        obtain ⟨x,hx,hxy⟩ := hA.surjOn hy
        have heq : (M.T i).forward (A x) = x := hAmap hx
        rw [← hxy,hBmap (hA.mapsTo hx),heq]
        exact hx
      · intro x hx y hy hxy
        have he : (M.T i).forward x=(M.T i).forward y := by
          rw [← hBmap hx,← hBmap hy]
          exact hxy
        exact ((M.T i).leftInverse (mixed_referenceFace_subset M i v hx)).symm.trans
          ((congrArg (M.T i).inverse he).trans
            ((M.T i).leftInverse (mixed_referenceFace_subset M i v hy)))
      · intro x hx
        exact ⟨A x,hA.mapsTo hx,(hBmap (hA.mapsTo hx)).trans (hAmap hx)⟩
    refine ⟨u,v,A,B,hGcross.trans hu.symm,hGcross.trans hOldface.symm,?_,?_,?_,hBmap⟩
    · rw [hnewref]
      exact hA
    · rw [hnewref]
      exact hAmap
    · rw [hnewref]
      exact hB
  · have hs0 := Finset.not_nonempty_iff_eq_empty.mp hsne
    have hempty : simplicialTopCellHull N.complex q ∩ (M.T i).cell=∅ := by
      rw [hcross,hs0,mixed_physicalFace_empty,inter_empty]
    refine ⟨∅,∅,AffineMap.id ℝ (E d),AffineMap.id ℝ (E d),?_,?_,?_,?_,?_,?_⟩
    · rw [hempty,mixed_physicalFace_empty]
    · rw [hempty,mixed_physicalFace_empty]
    · rw [mixed_referenceFace_empty,mixed_referenceFace_empty]
      exact ⟨fun _ hx => hx.elim,fun _ hx => hx.elim,fun _ hx => hx.elim⟩
    · rw [mixed_referenceFace_empty]
      exact fun _ hx => hx.elim
    · rw [mixed_referenceFace_empty,mixed_referenceFace_empty]
      exact ⟨fun _ hx => hx.elim,fun _ hx => hx.elim,fun _ hx => hx.elim⟩
    · rw [mixed_referenceFace_empty]
      exact fun _ hx => hx.elim

/-- The actual common face and affine coordinate maps in both directions
for one inserted cell and one unchanged exterior cell. All maps agree on
the entire common reference faces, including every lower-dimensional point. -/
theorem mixedCrossFaces (hface : M.FaceToFace) (hcompat : M.CompatibleMaps)
    (htrace : restrictComplex N.complex (frontier (M.T host).cell)=
      simplexBoundaryComplex (physicalBasis M host haffine))
    (q : simplicialTopCells N.complex) (i : Fin M.n) (hi : i≠host) :
    ∃ u v, ∃ A B : E d →ᵃ[ℝ] E d,
      simplicialTopCellHull N.complex q ∩ (M.T i).cell=
        (mixedMesh M host N haffine).physicalFace (mixedInsertedIndex M host N haffine q) u ∧
      simplicialTopCellHull N.complex q ∩ (M.T i).cell=M.physicalFace i v ∧
      BijOn A ((mixedMesh M host N haffine).referenceFace
        (mixedInsertedIndex M host N haffine q) u) (M.referenceFace i v) ∧
      EqOn ((M.T i).forward ∘ A) id ((mixedMesh M host N haffine).referenceFace
        (mixedInsertedIndex M host N haffine q) u) ∧
      BijOn B (M.referenceFace i v) ((mixedMesh M host N haffine).referenceFace
        (mixedInsertedIndex M host N haffine q) u) ∧
      EqOn B (M.T i).forward (M.referenceFace i v) := by
  exact mixedCrossFaces_of_pair M host N haffine hface htrace q i hi
    (hcompat host i hi.symm) (hcompat i host hi)

/-- Face-to-face geometry only needs the actual cross-intersection faces.
Chart agreement is a separate property and is not added to this premise. -/
theorem mixedFaceToFace_of_crossFaces (hface : M.FaceToFace)
    (hcross : ∀ (q : simplicialTopCells N.complex) (i : Fin M.n), i≠host →
      ∃ u v,
        simplicialTopCellHull N.complex q ∩ (M.T i).cell=
          (mixedMesh M host N haffine).physicalFace (mixedInsertedIndex M host N haffine q) u ∧
        simplicialTopCellHull N.complex q ∩ (M.T i).cell=M.physicalFace i v) :
    (mixedMesh M host N haffine).FaceToFace := by
  intro j l hjl
  rcases mixedIndex_cases M host N haffine j with ⟨i,hi,rfl⟩ | ⟨q,rfl⟩
  · rcases mixedIndex_cases M host N haffine l with ⟨a,ha,rfl⟩ | ⟨r,rfl⟩
    · have hia : i≠a := by
        intro he
        subst a
        exact hjl rfl
      obtain ⟨s,t,hs,ht⟩ := hface i a hia
      refine ⟨s,t,?_,?_⟩
      · simpa only [mixedExterior_cell,mixedExterior_physicalFace] using hs
      · simpa only [mixedExterior_cell,mixedExterior_physicalFace] using ht
    · obtain ⟨u,v,hu,hv⟩ := hcross r i hi
      refine ⟨v,u,?_,?_⟩
      · simpa only [mixedExterior_cell,mixedInserted_cell,identitySimplexCell,
          mixedExterior_physicalFace,inter_comm] using hv
      · simpa only [mixedExterior_cell,mixedInserted_cell,identitySimplexCell,inter_comm] using hu
  · rcases mixedIndex_cases M host N haffine l with ⟨i,hi,rfl⟩ | ⟨r,rfl⟩
    · obtain ⟨u,v,hu,hv⟩ := hcross q i hi
      refine ⟨u,v,?_,?_⟩
      · simpa only [mixedExterior_cell,mixedInserted_cell,identitySimplexCell] using hu
      · simpa only [mixedExterior_cell,mixedInserted_cell,identitySimplexCell,
          mixedExterior_physicalFace] using hv
    · let f : Finset (E d) := q.val ∩ r.val
      obtain ⟨s,hs⟩ := mixedInserted_face_of_subset M host N haffine q f Finset.inter_subset_left
      obtain ⟨t,ht⟩ := mixedInserted_face_of_subset M host N haffine r f Finset.inter_subset_right
      have hh : simplicialTopCellHull N.complex q ∩ simplicialTopCellHull N.complex r=
          convexHull ℝ (f : Set (E d)) := by
        simpa only [simplicialTopCellHull,f,Finset.coe_inter] using
          N.complex.convexHull_inter_convexHull q.property.1 r.property.1
      refine ⟨s,t,?_,?_⟩
      · simpa only [mixedInserted_cell,identitySimplexCell] using hh.trans hs.symm
      · simpa only [mixedInserted_cell,identitySimplexCell] using hh.trans ht.symm

/-- Every ordered pair of actual new cells has a whole common face on
both sides. Cross pairs use the original compatible shared-face maps. -/
theorem mixedFaceToFace (hface : M.FaceToFace) (hcompat : M.CompatibleMaps)
    (htrace : restrictComplex N.complex (frontier (M.T host).cell)=
      simplexBoundaryComplex (physicalBasis M host haffine)) :
    (mixedMesh M host N haffine).FaceToFace := by
  apply mixedFaceToFace_of_crossFaces M host N haffine hface
  intro q i hi
  obtain ⟨u,v,A,B,hu,hv,_⟩ := mixedCrossFaces M host N haffine hface hcompat htrace q i hi
  exact ⟨u,v,hu,hv⟩

/-- Full chart agreement for every choice of faces representing the
actual common carrier. Both ordered cross directions are proved using
the same old chart identities; this is stronger than equality of faces. -/
theorem mixedCompatibleMaps (hface : M.FaceToFace) (hcompat : M.CompatibleMaps)
    (htrace : restrictComplex N.complex (frontier (M.T host).cell)=
      simplexBoundaryComplex (physicalBasis M host haffine)) :
    (mixedMesh M host N haffine).CompatibleMaps := by
  intro j l hjl s t hs ht
  rcases mixedIndex_cases M host N haffine j with ⟨i,hi,rfl⟩ | ⟨q,rfl⟩
  · rcases mixedIndex_cases M host N haffine l with ⟨a,ha,rfl⟩ | ⟨q,rfl⟩
    · have hia : i≠a := by
        intro he
        subst a
        exact hjl rfl
      obtain ⟨A,hA,hmap⟩ := hcompat i a hia s t
        (by simpa only [mixedExterior_physicalFace,mixedExterior_cell] using hs)
        (by simpa only [mixedExterior_physicalFace,mixedExterior_cell] using ht)
      refine ⟨A,?_,?_⟩
      · simpa only [mixedExterior_referenceFace] using hA
      · simpa only [mixedExterior_referenceFace,mixedExterior_cell] using hmap
    · obtain ⟨u,v,A,B,hu,hv,hA,hAmap,hB,hBmap⟩ :=
        mixedCrossFaces M host N haffine hface hcompat htrace q i hi
      have hs' : M.physicalFace i s=
          simplicialTopCellHull N.complex q ∩ (M.T i).cell := by
        simpa only [mixedExterior_physicalFace,mixedExterior_cell,mixedInserted_cell,
          identitySimplexCell,inter_comm] using hs
      have hOld := mixed_referenceFace_eq_of_physicalFace_eq M i s v (hs'.trans hv)
      have hNew := mixed_referenceFace_eq_of_physicalFace_eq (mixedMesh M host N haffine)
        (mixedInsertedIndex M host N haffine q) t u
        (ht.trans (by simpa only [mixedExterior_cell,mixedInserted_cell,identitySimplexCell,
          inter_comm] using hu))
      refine ⟨B,?_,?_⟩
      · rw [mixedExterior_referenceFace,hOld,hNew]
        exact hB
      · rw [mixedExterior_cell,mixedInserted_cell,mixedExterior_referenceFace,hOld]
        exact hBmap
  · rcases mixedIndex_cases M host N haffine l with ⟨i,hi,rfl⟩ | ⟨r,rfl⟩
    · obtain ⟨u,v,A,B,hu,hv,hA,hAmap,hB,hBmap⟩ :=
        mixedCrossFaces M host N haffine hface hcompat htrace q i hi
      have ht' : M.physicalFace i t=
          simplicialTopCellHull N.complex q ∩ (M.T i).cell := by
        simpa only [mixedExterior_physicalFace,mixedExterior_cell,mixedInserted_cell,
          identitySimplexCell] using ht
      have hOld := mixed_referenceFace_eq_of_physicalFace_eq M i t v (ht'.trans hv)
      have hNew := mixed_referenceFace_eq_of_physicalFace_eq (mixedMesh M host N haffine)
        (mixedInsertedIndex M host N haffine q) s u
        (hs.trans (by simpa only [mixedExterior_cell,mixedInserted_cell,identitySimplexCell] using hu))
      refine ⟨A,?_,?_⟩
      · rw [mixedExterior_referenceFace,hNew,hOld]
        exact hA
      · rw [mixedExterior_cell,mixedInserted_cell,hNew]
        exact hAmap
    · have hRef : (mixedMesh M host N haffine).referenceFace
          (mixedInsertedIndex M host N haffine q) s=
          (mixedMesh M host N haffine).referenceFace (mixedInsertedIndex M host N haffine r) t :=
        (mixedInserted_face_eq_referenceFace M host N haffine q s).symm.trans
          (hs.trans (ht.symm.trans (mixedInserted_face_eq_referenceFace M host N haffine r t)))
      refine ⟨AffineMap.id ℝ (E d),?_,?_⟩
      · exact ⟨fun _ hx => hRef ▸ hx,fun _ _ _ _ he => he,
          fun x hx => ⟨x,hRef.symm ▸ hx,rfl⟩⟩
      · rw [mixedInserted_cell,mixedInserted_cell]
        intro x hx
        rfl

end Mixed
end RitzPk.Completion.Public.AvailableHost
