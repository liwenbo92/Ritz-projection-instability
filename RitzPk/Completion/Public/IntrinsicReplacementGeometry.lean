import RitzPk.Completion.Core.IntrinsicStages
import RitzPk.Completion.Public.AvailableHostMixedFaces

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.AvailableHost
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set MeasureTheory
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- A whole affine chart maps each entire reference face bijectively onto
its actual physical face. Only on-cell chart values are used. -/
theorem mixed_chart_face_forward (M : MappedMesh D) (i : Fin M.n)
    (haffine : M.WholeMapAffine i) (s : Finset (Fin (d+1))) :
    BijOn (chartEquiv M i haffine) (M.referenceFace i s) (M.physicalFace i s) := by
  refine ⟨?_,(chartEquiv M i haffine).injective.injOn,?_⟩
  · intro x hx
    exact ⟨x,hx,chartEquiv_forward M i haffine (mixed_referenceFace_subset M i s hx)⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,(chartEquiv_forward M i haffine
      (mixed_referenceFace_subset M i s hx)).symm⟩

/-- Equal physical face sets on two actual affine cells give a whole
affine reference-face identification. Its map is the second inverse
chart composed with the first chart, not an assumed face parameterization. -/
theorem affine_reference_face_map (M : MappedMesh D) (i j : Fin M.n)
    (hi : M.WholeMapAffine i) (hj : M.WholeMapAffine j)
    (s t : Finset (Fin (d+1))) (he : M.physicalFace i s=M.physicalFace j t) :
    ∃ A : E d →ᵃ[ℝ] E d,
      BijOn A (M.referenceFace i s) (M.referenceFace j t) ∧
      EqOn ((M.T j).forward ∘ A) (M.T i).forward (M.referenceFace i s) := by
  let A : E d →ᵃ[ℝ] E d :=
    (chartEquiv M j hj).symm.toAffineMap.comp (chartEquiv M i hi).toAffineMap
  have hfirst : BijOn (chartEquiv M i hi) (M.referenceFace i s) (M.physicalFace j t) := by
    rw [← he]
    exact mixed_chart_face_forward M i hi s
  have hsecond := mixed_chart_face_inverse M j hj t
  have hA : BijOn A (M.referenceFace i s) (M.referenceFace j t) :=
    hsecond.comp hfirst
  refine ⟨A,hA,?_⟩
  intro x hx
  have hy := mixed_referenceFace_subset M j t (hA.mapsTo hx)
  change (M.T j).forward (A x)=(M.T i).forward x
  rw [chartEquiv_forward M j hj hy]
  change chartEquiv M j hj ((chartEquiv M j hj).symm (chartEquiv M i hi x))=
    (M.T i).forward x
  rw [(chartEquiv M j hj).apply_symm_apply]
  exact (chartEquiv_forward M i hi (mixed_referenceFace_subset M i s hx)).symm

section Mixed
variable (M : MappedMesh D) (host : Fin M.n)
  (N : BoundaryFittedMesh (hostOpen M host)) (haffine : M.WholeMapAffine host)

/-- Cross faces require affinity only if this old neighbor actually
meets the host. Both ordered maps are constructed from its chart; an
empty intersection needs no affine hypothesis on the exterior cell. -/
theorem mixedCrossFaces_of_affine_neighbor (hface : M.FaceToFace)
    (htrace : restrictComplex N.complex (frontier (M.T host).cell)=
      simplexBoundaryComplex (physicalBasis M host haffine))
    (q : simplicialTopCells N.complex) (i : Fin M.n) (hi : i≠host)
    (haffine_i : ((M.T host).cell ∩ (M.T i).cell).Nonempty → M.WholeMapAffine i) :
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
  by_cases hmeet : ((M.T host).cell ∩ (M.T i).cell).Nonempty
  · apply mixedCrossFaces_of_pair M host N haffine hface htrace q i hi
    · intro s t hs ht
      exact affine_reference_face_map M host i haffine (haffine_i hmeet) s t
        (hs.trans ht.symm)
    · intro s t hs ht
      exact affine_reference_face_map M i host (haffine_i hmeet) haffine s t
        (hs.trans ht.symm)
  · have hempty : simplicialTopCellHull N.complex q ∩ (M.T i).cell=∅ := by
      ext x
      constructor
      · intro hx
        exact (hmeet ⟨x,fillingCell_subset_host M host N haffine q hx.1,hx.2⟩).elim
      · intro hx
        exact hx.elim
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

/-- The same actual mixed mesh is face to face when every touching old
neighbor is affine. The exterior-exterior pairs retain their old physical
faces and require no new chart-compatibility claim. -/
theorem mixedFaceToFace_of_affine_neighbors (hface : M.FaceToFace)
    (hneighbors : ∀ i : Fin M.n, i≠host →
      ((M.T host).cell ∩ (M.T i).cell).Nonempty → M.WholeMapAffine i)
    (htrace : restrictComplex N.complex (frontier (M.T host).cell)=
      simplexBoundaryComplex (physicalBasis M host haffine)) :
    (mixedMesh M host N haffine).FaceToFace := by
  apply mixedFaceToFace_of_crossFaces M host N haffine hface
  intro q i hi
  obtain ⟨u,v,A,B,hu,hv,_⟩ := mixedCrossFaces_of_affine_neighbor M host N haffine
    hface htrace q i hi (hneighbors i hi)
  exact ⟨u,v,hu,hv⟩

end Mixed
end RitzPk.Completion.Public.AvailableHost

namespace RitzPk.Completion.Public.IntrinsicHost
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ : ℝ}

/-- Eventual affinity on the actual host compact set controls all cells
that meet the selected host, including contacts along lower faces. The
onset of this consequence may be later than the host selection's onset. -/
theorem eventually_affine_neighbors (B : AffineInteriorFamily Ω κ) (H : AffineHostData B) :
    ∀ᶠ J in atTop, ∀ hJ : H.onset≤J, ∀ i : Fin (B.mesh J).n,
      i≠H.host J hJ →
      (((B.mesh J).T (H.host J hJ)).cell ∩ ((B.mesh J).T i).cell).Nonempty →
        (B.mesh J).WholeMapAffine i := by
  filter_upwards [B.eventuallyAffine H.compact H.compactness H.inside] with J hJ
  intro hOn i _ hmeet
  apply hJ i
  obtain ⟨x,hxhost,hxi⟩ := hmeet
  exact (show (((B.mesh J).T i).cell ∩ H.compact).Nonempty from
    ⟨x,hxi,H.hostInside J hOn hxhost⟩).ne_empty

end RitzPk.Completion.Public.IntrinsicHost

namespace RitzPk.Completion.EnclosedSeed.AvailableHostFilling
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Metric
open Public Public.AvailableHost
open scoped Classical

variable {n k : ℕ} {S : EnclosedSeed (n+1) k} {hk : 0<k} {I : S.CanonicalInputs hk}
  {D : TopologicalSpace.Opens (E (n+1))} {M : MappedMesh D} {host : Fin M.n}
  {haffine : M.WholeMapAffine host} {center : E (n+1)} {ρ a b κ : ℝ}
  {hρ : 0<ρ} {N : ℕ} {hH : 0<Metric.diam (M.T host).cell}
  (F : S.AvailableHostFilling hk I M host haffine center ρ a b κ hρ N hH)

/-- Every field of the original intrinsic replacement is supplied on
the actual mixed mesh. No global CompatibleMaps or BoundaryFitted premise
is inserted into the intrinsic interface. -/
def intrinsicReplacement (hd : 2≤n+1) (hface : M.FaceToFace)
    (hneighbors : ∀ i : Fin M.n, i≠host →
      ((M.T host).cell ∩ (M.T i).cell).Nonempty → M.WholeMapAffine i)
    (J : ℕ) : IntrinsicOneHostReplacement M where
  host := host
  mesh := F.mappedMesh J
  refinement := {
    parent := mixedParent M host (F.mesh J) haffine
    reference := mixedReference M host (F.mesh J) haffine
    referenceInto := mixedReference_into M host (F.mesh J) haffine
    unchanged := mixedUnchanged M host (F.mesh J) haffine }
  everyExterior := mixedEveryExterior M host (F.mesh J) haffine
  noExtraExterior := mixedNoExtraExterior M host (F.mesh J) haffine
  wholeOuterFacets := F.mappedMesh_wholeOuterFacets (by omega) J
  faceToFace := mixedFaceToFace_of_affine_neighbors M host (F.mesh J) haffine
    hface hneighbors (F.outer J)
  maximumUpper := mixedMaximum_upper M host (F.mesh J) haffine
  maximumLower := by
    rw [F.mappedMesh_maximum_eq hd J]
    have hnonneg : 0≤M.maxDiameter :=
      (Metric.diam_nonneg : 0≤Metric.diam (M.T host).cell).trans
        (le_csSup M.diameterValues_finite.bddAbove ⟨host,rfl⟩)
    linarith
  minimumUpper := F.mappedMesh_minimum_upper J

@[simp] theorem intrinsicReplacement_host (hd : 2≤n+1) (hface : M.FaceToFace)
    (hneighbors : ∀ i : Fin M.n, i≠host →
      ((M.T host).cell ∩ (M.T i).cell).Nonempty → M.WholeMapAffine i) (J : ℕ) :
    (F.intrinsicReplacement hd hface hneighbors J).host=host := rfl

@[simp] theorem intrinsicReplacement_mesh (hd : 2≤n+1) (hface : M.FaceToFace)
    (hneighbors : ∀ i : Fin M.n, i≠host →
      ((M.T host).cell ∩ (M.T i).cell).Nonempty → M.WholeMapAffine i) (J : ℕ) :
    (F.intrinsicReplacement hd hface hneighbors J).mesh=F.mappedMesh J := rfl

@[simp] theorem intrinsicReplacement_parent (hd : 2≤n+1) (hface : M.FaceToFace)
    (hneighbors : ∀ i : Fin M.n, i≠host →
      ((M.T host).cell ∩ (M.T i).cell).Nonempty → M.WholeMapAffine i) (J : ℕ) :
    (F.intrinsicReplacement hd hface hneighbors J).refinement.parent=
      mixedParent M host (F.mesh J) haffine := rfl

end RitzPk.Completion.EnclosedSeed.AvailableHostFilling
