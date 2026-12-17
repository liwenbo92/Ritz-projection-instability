import RitzPk.Completion.Public.AvailableHostMixedCertificate

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.AvailableHost
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set MeasureTheory Metric
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

section Mixed
variable (M : MappedMesh D) (host : Fin M.n)
  (N : BoundaryFittedMesh (hostOpen M host)) (haffine : M.WholeMapAffine host)

@[simp] theorem mixedExterior_physicalFace (i : Fin M.n) (hi : i≠host)
    (s : Finset (Fin (d+1))) :
    (mixedMesh M host N haffine).physicalFace (mixedExteriorIndex M host N haffine i hi) s=
      M.physicalFace i s := by
  simp only [MappedMesh.physicalFace,MappedMesh.referenceFace,mixedMesh,
    mixedExteriorIndex,Equiv.symm_apply_apply,mixedCell,mixedVertices]

@[simp] theorem mixedInserted_physicalFace (s : simplicialTopCells N.complex)
    (t : Finset (Fin (d+1))) :
    (mixedMesh M host N haffine).physicalFace (mixedInsertedIndex M host N haffine s) t=
      convexHull ℝ (physicalTopCellBasis N.complex s '' (t : Set (Fin (d+1)))) := by
  simp only [MappedMesh.physicalFace,MappedMesh.referenceFace,mixedMesh,
    mixedInsertedIndex,Equiv.symm_apply_apply,mixedCell,mixedVertices,
    identitySimplexCell,Set.image_id]

/-- Every genuine vertex subset of an inserted simplex is one of its
literal physical faces in the new reference coordinates. -/
theorem mixedInserted_face_of_subset (s : simplicialTopCells N.complex)
    (f : Finset (E d)) (hf : f⊆s.val) :
    ∃ t : Finset (Fin (d+1)),
      (mixedMesh M host N haffine).physicalFace (mixedInsertedIndex M host N haffine s) t=
        convexHull ℝ (f : Set (E d)) := by
  let t : Finset (Fin (d+1)) := Finset.univ.filter (fun i => physicalTopCellBasis N.complex s i ∈ f)
  refine ⟨t,?_⟩
  rw [mixedInserted_physicalFace]
  congr 1
  ext x
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact (Finset.mem_filter.mp hi).2
  · intro hx
    have hxs : x ∈ range (physicalTopCellBasis N.complex s) := by
      rw [range_physicalTopCellBasis]
      exact hf hx
    obtain ⟨i,rfl⟩ := hxs
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hx⟩,rfl⟩

/-- Exact original boundary faces have complete owners in the actual
filling. Purity is derived from the actual full simplex carrier. -/
theorem mixedWholeProperFaces
    (htrace : restrictComplex N.complex (frontier (M.T host).cell)=
      simplexBoundaryComplex (physicalBasis M host haffine))
    (s : Finset (Fin (d+1))) (hsne : s.Nonempty) (hsproper : s≠Finset.univ) :
    ∃ j t, ((mixedMesh M host N haffine).T j).cell⊆(M.T host).cell ∧
      (mixedMesh M host N haffine).physicalFace j t=M.physicalFace host s := by
  let b := physicalBasis M host haffine
  let f : Finset (E d) := s.image b
  have hfB : f ∈ (simplexBoundaryComplex b).faces := by
    apply (simplexBoundaryComplex_mem_faces b f).mpr
    refine ⟨hsne.image b,?_,?_⟩
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      change b i ∈ (basisCellVertices b : Set (E d))
      rw [coe_basisCellVertices]
      exact mem_range_self i
    · intro he
      apply hsproper
      apply Finset.eq_univ_of_forall
      intro i
      have hbi : b i ∈ f := by
        rw [he]
        change b i ∈ (basisCellVertices b : Set (E d))
        rw [coe_basisCellVertices]
        exact mem_range_self i
      obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp hbi
      exact b.ind.injective hji ▸ hj
  have hfN : f ∈ N.complex.faces := by
    have hf : f ∈ (restrictComplex N.complex (frontier (M.T host).cell)).faces := by
      rw [htrace]
      exact hfB
    exact hf.1
  have hspace : N.complex.space=convexHull ℝ (range b) := by
    rw [N.carrier_eq,hostOpen_closure M host haffine]
    exact (physicalBasis_hull M host haffine).symm
  obtain ⟨v,hv,hfv,hcard⟩ := simplex_filling_face_contained_full_face b N.complex
    N.finite_faces hspace hfN
  let v' : simplicialTopCells N.complex := ⟨v,hv,hcard⟩
  obtain ⟨t,ht⟩ := mixedInserted_face_of_subset M host N haffine v' f hfv
  refine ⟨mixedInsertedIndex M host N haffine v',t,?_,?_⟩
  · simpa only [mixedInserted_cell,identitySimplexCell] using
      fillingCell_subset_host M host N haffine v'
  · rw [ht]
    simpa only [f,Finset.coe_image,b] using physicalBasis_face M host haffine s

theorem mixedWholeOuterFacets (hd : 1≤d)
    (htrace : restrictComplex N.complex (frontier (M.T host).cell)=
      simplexBoundaryComplex (physicalBasis M host haffine))
    (s : Finset (Fin (d+1))) (hs : s.card=d) :
    ∃ j t, ((mixedMesh M host N haffine).T j).cell⊆(M.T host).cell ∧
      (mixedMesh M host N haffine).physicalFace j t=M.physicalFace host s := by
  apply mixedWholeProperFaces M host N haffine htrace s
  · exact Finset.card_pos.mp (by omega)
  · intro he
    have hc := congrArg Finset.card he
    simp only [Finset.card_univ,Fintype.card_fin,hs] at hc
    omega

/-- Computational boundary fitting transfers on the same old open set,
including a host touching that boundary. No regular-open hypothesis is used. -/
theorem mixedBoundaryFitted (hboundary : M.BoundaryFitted)
    (htrace : restrictComplex N.complex (frontier (M.T host).cell)=
      simplexBoundaryComplex (physicalBasis M host haffine)) :
    (mixedMesh M host N haffine).BoundaryFitted := by
  intro x hx
  obtain ⟨i,s,hxs,hsfront⟩ := hboundary x hx
  by_cases he : i=host
  · subst i
    have hsne : s.Nonempty := by
      by_contra hn
      have hs0 := Finset.not_nonempty_iff_eq_empty.mp hn
      rw [← physicalBasis_face M host haffine s,hs0,Finset.coe_empty,
        Set.image_empty,convexHull_empty] at hxs
      exact hxs
    have hsproper : s≠Finset.univ := by
      intro hs
      have hwhole : M.physicalFace host s=(M.T host).cell := by
        rw [← physicalBasis_face M host haffine s,hs,Finset.coe_univ,Set.image_univ]
        exact physicalBasis_hull M host haffine
      obtain ⟨y,hy⟩ := M.interiorsNonempty host
      have hyfront := hsfront (hwhole.symm ▸ interior_subset hy)
      exact hyfront.2 (by simpa only [D.isOpen.interior_eq] using M.interiorsFit host hy)
    obtain ⟨j,t,hj,hface⟩ := mixedWholeProperFaces M host N haffine htrace s hsne hsproper
    exact ⟨j,t,hface.symm ▸ hxs,hface.symm ▸ hsfront⟩
  · refine ⟨mixedExteriorIndex M host N haffine i he,s,?_,?_⟩
    · simpa only [mixedExterior_physicalFace] using hxs
    · simpa only [mixedExterior_physicalFace] using hsfront

theorem mixedCell_subset_parent (j : Fin (mixedMesh M host N haffine).n) :
    ((mixedMesh M host N haffine).T j).cell⊆(M.T (mixedParent M host N haffine j)).cell :=
  cell_subset_of_unchanged_map _ _ _ (mixedReference_into M host N haffine j)
    (mixedUnchanged M host N haffine j)

theorem mixedMaximum_upper : (mixedMesh M host N haffine).maxDiameter≤M.maxDiameter := by
  obtain ⟨r,hr⟩ := (mixedMesh M host N haffine).diameterValues_finite.isCompact.exists_isGreatest
    (mixedMesh M host N haffine).diameterValues_nonempty
  obtain ⟨j,hj⟩ := hr.1
  change sSup (mixedMesh M host N haffine).diameterValues≤M.maxDiameter
  rw [hr.csSup_eq,← hj]
  exact (Metric.diam_mono (mixedCell_subset_parent M host N haffine j)
    (M.T (mixedParent M host N haffine j)).compactCell.isBounded).trans
    (le_csSup M.diameterValues_finite.bddAbove ⟨mixedParent M host N haffine j,rfl⟩)

/-- Exact local maximum preservation yields exact global preservation
on this actual mixed mesh, with no replacement oracle. -/
theorem mixedMaximum_eq (hmax : N.maxDiameter=Metric.diam (M.T host).cell) :
    (mixedMesh M host N haffine).maxDiameter=M.maxDiameter := by
  apply le_antisymm (mixedMaximum_upper M host N haffine)
  obtain ⟨r,hr⟩ := M.diameterValues_finite.isCompact.exists_isGreatest M.diameterValues_nonempty
  obtain ⟨i,hi⟩ := hr.1
  change sSup M.diameterValues≤_
  rw [hr.csSup_eq,← hi]
  by_cases he : i=host
  · subst i
    obtain ⟨s,hs⟩ := ((N.maxDiameter_isGreatest (M.interiorsNonempty host))).1
    have hdiam : Metric.diam (simplicialTopCellHull N.complex s)=Metric.diam (M.T host).cell :=
      hs.trans hmax
    dsimp only; rw [← hdiam]
    exact le_csSup (mixedMesh M host N haffine).diameterValues_finite.bddAbove
      ⟨mixedInsertedIndex M host N haffine s,by simp only [mixedInserted_cell,identitySimplexCell]⟩
  · exact le_csSup (mixedMesh M host N haffine).diameterValues_finite.bddAbove
      ⟨mixedExteriorIndex M host N haffine i he,by simp only [mixedExterior_cell]⟩

theorem mixedMinimum_upper : (mixedMesh M host N haffine).minDiameter≤M.minDiameter := by
  obtain ⟨r,hr⟩ := M.diameterValues_finite.isCompact.exists_isLeast M.diameterValues_nonempty
  obtain ⟨i,hi⟩ := hr.1
  change _≤sInf M.diameterValues
  rw [hr.csInf_eq,← hi]
  by_cases he : i=host
  · subst i
    obtain ⟨r,⟨s,hs⟩⟩ := N.diameterValues_nonempty (M.interiorsNonempty host)
    have hm : (mixedMesh M host N haffine).minDiameter≤Metric.diam (simplicialTopCellHull N.complex s) :=
      csInf_le (mixedMesh M host N haffine).diameterValues_finite.bddBelow
        ⟨mixedInsertedIndex M host N haffine s,by simp only [mixedInserted_cell,identitySimplexCell]⟩
    exact hm.trans (Metric.diam_mono (fillingCell_subset_host M host N haffine s)
      (M.T host).compactCell.isBounded)
  · exact csInf_le (mixedMesh M host N haffine).diameterValues_finite.bddBelow
      ⟨mixedExteriorIndex M host N haffine i he,by simp only [mixedExterior_cell]⟩

theorem mixedMinimum_lower : min M.minDiameter N.minDiameter≤
    (mixedMesh M host N haffine).minDiameter := by
  obtain ⟨r,hr⟩ := (mixedMesh M host N haffine).diameterValues_finite.isCompact.exists_isLeast
    (mixedMesh M host N haffine).diameterValues_nonempty
  obtain ⟨j,hj⟩ := hr.1
  change min M.minDiameter N.minDiameter≤sInf (mixedMesh M host N haffine).diameterValues
  rw [hr.csInf_eq,← hj]
  rcases mixedIndex_cases M host N haffine j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · dsimp only; rw [mixedExterior_cell]
    exact (min_le_left _ _).trans (csInf_le M.diameterValues_finite.bddBelow ⟨i,rfl⟩)
  · dsimp only; rw [mixedInserted_cell]
    exact (min_le_right _ _).trans (csInf_le N.diameterValues_finite.bddBelow ⟨s,rfl⟩)

theorem mixedShape {κold κnew : ℝ} (hold : M.ShapeBound κold) (hnew : N.ShapeBound κnew) :
    (mixedMesh M host N haffine).ShapeBound (max κold κnew) := by
  intro j
  rcases mixedIndex_cases M host N haffine j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · rw [mixedExterior_cell]
    exact ⟨(hold i).1,(hold i).2.trans (le_max_left _ _)⟩
  · rw [mixedInserted_cell]
    exact ⟨(hnew s).1,(hnew s).2.trans (le_max_right _ _)⟩

theorem mixedParent_frontier (j : Fin (mixedMesh M host N haffine).n) (x : E d)
    (hx : x ∈ ((mixedMesh M host N haffine).T j).cell)
    (hxD : x ∈ frontier (D : Set (E d))) :
    x ∈ frontier (M.T (mixedParent M host N haffine j)).cell := by
  refine ⟨subset_closure (mixedCell_subset_parent M host N haffine j hx),?_⟩
  intro hxint
  exact hxD.2 (by simpa only [D.isOpen.interior_eq] using
    M.interiorsFit (mixedParent M host N haffine j) hxint)

end Mixed

end RitzPk.Completion.Public.AvailableHost

namespace RitzPk.Completion.EnclosedSeed.AvailableHostFilling
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Metric
open Public.AvailableHost
open scoped Classical

variable {n k : ℕ} {S : EnclosedSeed (n+1) k} {hk : 0<k} {I : S.CanonicalInputs hk}
  {D : TopologicalSpace.Opens (E (n+1))} {M : MappedMesh D} {host : Fin M.n}
  {haffine : M.WholeMapAffine host} {center : E (n+1)} {ρ a b κ : ℝ}
  {hρ : 0<ρ} {N : ℕ} {hH : 0<Metric.diam (M.T host).cell}
  (F : S.AvailableHostFilling hk I M host haffine center ρ a b κ hρ N hH)

theorem mappedMesh_maximum_eq (hd : 2≤n+1) (J : ℕ) :
    (F.mappedMesh J).maxDiameter=M.maxDiameter :=
  mixedMaximum_eq M host (F.mesh J) haffine (F.mesh_maximum_eq hd J)

theorem mappedMesh_minimum_upper (J : ℕ) : (F.mappedMesh J).minDiameter≤M.minDiameter :=
  mixedMinimum_upper M host (F.mesh J) haffine

/-- The original old-minimum term survives on the actual mixed mesh. -/
theorem mappedMesh_minimum_lower (J : ℕ) :
    min M.minDiameter (a*Metric.diam (M.T host).cell*I.ratio^(2*(I.intercept+I.slope*J))) ≤
      (F.mappedMesh J).minDiameter :=
  (min_le_min le_rfl (F.mesh_minimum_lower J)).trans
    (mixedMinimum_lower M host (F.mesh J) haffine)

theorem mappedMesh_shape {κold : ℝ} (hold : M.ShapeBound κold) (J : ℕ) :
    (F.mappedMesh J).ShapeBound (max κold κ) :=
  mixedShape M host (F.mesh J) haffine hold (F.mesh_shape J)

theorem mappedMesh_wholeOuterFacets (hd : 1≤n+1) (J : ℕ)
    (s : Finset (Fin ((n+1)+1))) (hs : s.card=n+1) :
    ∃ j t, ((F.mappedMesh J).T j).cell⊆(M.T host).cell ∧
      (F.mappedMesh J).physicalFace j t=M.physicalFace host s :=
  mixedWholeOuterFacets M host (F.mesh J) haffine hd (F.outer J) s hs

theorem mappedMesh_boundary (hboundary : M.BoundaryFitted) (J : ℕ) :
    (F.mappedMesh J).BoundaryFitted :=
  mixedBoundaryFitted M host (F.mesh J) haffine hboundary (F.outer J)

/-- The original boundary-parent diameter condition is proved using the
literal parent map of this same mesh. Exterior cells are unchanged;
boundary-touching inserted cells belong to the one fixed physical collar. -/
theorem mappedMesh_boundary_parent_diameter (J : ℕ) (j : Fin (F.mappedMesh J).n)
    (hcontact : (((F.mappedMesh J).T j).cell ∩ frontier (D : Set (E (n+1)))).Nonempty) :
    min 1 a * Metric.diam (M.T (mixedParent M host (F.mesh J) haffine j)).cell ≤
      Metric.diam ((F.mappedMesh J).T j).cell := by
  rcases mixedIndex_cases M host (F.mesh J) haffine j with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · simp only [mappedMesh,mixedExterior_cell,mixedExterior_parent]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) a)
      (Metric.diam_nonneg : 0≤Metric.diam (M.T i).cell)
  · simp only [mappedMesh,mixedInserted_cell,mixedInserted_parent,identitySimplexCell] at hcontact ⊢
    exact (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) a) Metric.diam_nonneg).trans
      (F.boundary_cell_diameter J s hcontact)

theorem mappedMesh_parent_frontier (J : ℕ) (j : Fin (F.mappedMesh J).n)
    (x : E (n+1)) (hx : x ∈ frontier ((F.mappedMesh J).T j).cell)
    (hxD : x ∈ frontier (D : Set (E (n+1)))) :
    x ∈ frontier (M.T (mixedParent M host (F.mesh J) haffine j)).cell := by
  apply mixedParent_frontier M host (F.mesh J) haffine j x _ hxD
  simpa only [((F.mappedMesh J).T j).compactCell.isClosed.closure_eq] using! frontier_subset_closure hx

end RitzPk.Completion.EnclosedSeed.AvailableHostFilling
