import RitzPk.Completion.Geometry.FixedChartTopology
import RitzPk.Completion.Public.AvailableHostFaceRestriction
import RitzMain.Geometry.GlobalVertexOrder

/-!
# One physical vertex order for all original mapped charts

The original physical vertices need not form affine physical simplices.
Only their injectivity inside each original chart is used.  One rank on
their actual finite union orders every reference simplex.  Original full
face compatibility implies that its reference-face vertices match the
same physical vertices, so each nonempty shared face receives two actual
increasing embeddings for this one rank.  The original affine face map
is retained; it is not required to have an ambient inverse.

This is the face-order ingredient of compatible reference refinement,
not a supplied conclusion asserting that the refined mesh is conforming.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.FixedChart
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

def physicalVertex (M : MappedMesh D) (i : Fin M.n) (a : Fin (d+1)) : E d :=
  (M.T i).forward (M.vertices i a)

theorem reference_vertex_mem (M : MappedMesh D) (i : Fin M.n) (a : Fin (d+1)) :
    M.vertices i a ∈ (M.T i).refCell := by
  rw [M.refSimplex i]
  exact subset_convexHull ℝ _ (mem_range_self a)

theorem physicalVertex_mem (M : MappedMesh D) (i : Fin M.n) (a : Fin (d+1)) :
    physicalVertex M i a ∈ (M.T i).cell :=
  (M.T i).mapsForward (reference_vertex_mem M i a)

theorem physicalVertex_injective (M : MappedMesh D) (i : Fin M.n) :
    Function.Injective (physicalVertex M i) := by
  intro a b h
  exact (M.independent i).injective (forward_injOn M i
    (reference_vertex_mem M i a) (reference_vertex_mem M i b) h)

def physicalVertexRank (M : MappedMesh D) : E d → ℕ :=
  vertexRank (finiteVertexUnion (physicalVertex M))

def physicalVertexPermutation (M : MappedMesh D) (i : Fin M.n) :
    Equiv.Perm (Fin (d+1)) := globalVertexPermutation (physicalVertex M) i

def orderedReferenceBasis (M : MappedMesh D) (i : Fin M.n) :
    AffineBasis (Fin (d+1)) ℝ (E d) :=
  (referenceBasis M i).reindex (physicalVertexPermutation M i).symm

@[simp] theorem orderedReferenceBasis_apply (M : MappedMesh D) (i : Fin M.n)
    (a : Fin (d+1)) :
    orderedReferenceBasis M i a = M.vertices i (physicalVertexPermutation M i a) := by
  simp only [orderedReferenceBasis, AffineBasis.reindex_apply, Equiv.symm_symm]
  rfl

theorem orderedReferenceBasis_range (M : MappedMesh D) (i : Fin M.n) :
    range (orderedReferenceBasis M i) = range (M.vertices i) := by
  change range (M.vertices i ∘ (physicalVertexPermutation M i).symm.symm) = _
  exact (physicalVertexPermutation M i).surjective.range_comp _

theorem orderedReferenceBasis_hull (M : MappedMesh D) (i : Fin M.n) :
    affineBasisHull (orderedReferenceBasis M i) = (M.T i).refCell := by
  rw [affineBasisHull, orderedReferenceBasis_range, ← M.refSimplex i]

def orderedPhysicalVertex (M : MappedMesh D) (i : Fin M.n) (a : Fin (d+1)) : E d :=
  (M.T i).forward (orderedReferenceBasis M i a)

theorem orderedPhysicalVertex_apply (M : MappedMesh D) (i : Fin M.n)
    (a : Fin (d+1)) :
    orderedPhysicalVertex M i a = physicalVertex M i (physicalVertexPermutation M i a) := by
  rw [orderedPhysicalVertex, orderedReferenceBasis_apply]
  rfl

theorem orderedPhysicalVertex_strictMono (M : MappedMesh D) (i : Fin M.n) :
    StrictMono (physicalVertexRank M ∘ orderedPhysicalVertex M i) := by
  simpa only [Function.comp_def, physicalVertexRank, orderedPhysicalVertex_apply,
    physicalVertexPermutation] using
    globalVertexPermutation_strictMono (physicalVertex M) (physicalVertex_injective M) i

theorem orderedPhysicalVertex_range (M : MappedMesh D) (i : Fin M.n) :
    range (orderedPhysicalVertex M i) = range (physicalVertex M i) := by
  have he : orderedPhysicalVertex M i = physicalVertex M i ∘ physicalVertexPermutation M i := by
    funext a
    exact orderedPhysicalVertex_apply M i a
  rw [he]
  exact (physicalVertexPermutation M i).surjective.range_comp _

/-- The actual compatible affine face map identifies literal physical
vertices, not just points of the same curved face carrier. -/
theorem compatible_face_vertex (M : MappedMesh D) (i j : Fin M.n)
    (s t : Finset (Fin (d+1))) (A : E d →ᵃ[ℝ] E d)
    (hA : BijOn A (M.referenceFace i s) (M.referenceFace j t))
    (hmap : EqOn ((M.T j).forward ∘ A) (M.T i).forward (M.referenceFace i s))
    (a : Fin (d+1)) (ha : a ∈ s) :
    ∃ b ∈ t, A (M.vertices i a) = M.vertices j b ∧
      physicalVertex M i a = physicalVertex M j b := by
  obtain ⟨b, hb, hab⟩ := Public.AvailableHost.affine_face_vertex
    (referenceBasis M i) (referenceBasis M j) s t A hA a ha
  refine ⟨b, hb, hab, ?_⟩
  have hpoint : M.vertices i a ∈ M.referenceFace i s :=
    subset_convexHull ℝ _ (mem_image_of_mem _ ha)
  exact (hmap hpoint).symm.trans (congrArg (M.T j).forward hab)

theorem reference_vertex_mem_face_iff (M : MappedMesh D) (i : Fin M.n)
    (s : Finset (Fin (d+1))) (a : Fin (d+1)) :
    M.vertices i a ∈ M.referenceFace i s ↔ a ∈ s := by
  constructor
  · intro ha
    by_contra hnot
    have hz := coord_eq_zero_on_vertex_face (referenceBasis M i)
      (s : Set (Fin (d+1))) ha hnot
    change (referenceBasis M i).coord a (referenceBasis M i a) = 0 at hz
    rw [(referenceBasis M i).coord_apply_eq] at hz
    norm_num at hz
  · intro ha
    exact subset_convexHull ℝ _ (mem_image_of_mem _ ha)

/-- Membership of a physical vertex in its own actual curved face is
equivalent to membership of its original reference label. -/
theorem physical_vertex_mem_face_iff (M : MappedMesh D) (i : Fin M.n)
    (s : Finset (Fin (d+1))) (a : Fin (d+1)) :
    physicalVertex M i a ∈ M.physicalFace i s ↔ a ∈ s := by
  constructor
  · rintro ⟨x, hx, he⟩
    have heq : x = M.vertices i a := forward_injOn M i
      (referenceFace_subset M i s hx) (reference_vertex_mem M i a) he
    exact (reference_vertex_mem_face_iff M i s a).mp (heq ▸ hx)
  · intro ha
    exact mem_image_of_mem _ ((reference_vertex_mem_face_iff M i s a).mpr ha)

/-- The original face indices are precisely the physical vertices
shared with the other cell.  This equality is derived, not assumed. -/
theorem shared_vertex_indices (M : MappedMesh D) (hcompat : M.CompatibleMaps)
    (i j : Fin M.n) (hij : i ≠ j) (s t : Finset (Fin (d+1)))
    (hs : M.physicalFace i s = (M.T i).cell ∩ (M.T j).cell)
    (ht : M.physicalFace j t = (M.T i).cell ∩ (M.T j).cell)
    (a : Fin (d+1)) : a ∈ s ↔ physicalVertex M i a ∈ range (physicalVertex M j) := by
  constructor
  · intro ha
    obtain ⟨A, hA, hmap⟩ := hcompat i j hij s t hs ht
    obtain ⟨b, hb, hab, hphysical⟩ := compatible_face_vertex M i j s t A hA hmap a ha
    exact ⟨b, hphysical.symm⟩
  · rintro ⟨b, hb⟩
    apply (physical_vertex_mem_face_iff M i s a).mp
    rw [hs]
    refine ⟨physicalVertex_mem M i a, ?_⟩
    rw [← hb]
    exact physicalVertex_mem M j b

theorem shared_physical_vertices (M : MappedMesh D) (hcompat : M.CompatibleMaps)
    (i j : Fin M.n) (hij : i ≠ j) (s t : Finset (Fin (d+1)))
    (hs : M.physicalFace i s = (M.T i).cell ∩ (M.T j).cell)
    (ht : M.physicalFace j t = (M.T i).cell ∩ (M.T j).cell) :
    physicalVertex M i '' (s : Set (Fin (d+1))) =
      range (physicalVertex M i) ∩ range (physicalVertex M j) := by
  ext y
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨mem_range_self a, (shared_vertex_indices M hcompat i j hij s t hs ht a).mp ha⟩
  · rintro ⟨⟨a, rfl⟩, ha⟩
    exact ⟨a, (shared_vertex_indices M hcompat i j hij s t hs ht a).mpr ha, rfl⟩

/-- The common rank gives increasing embeddings of the same complete
physical vertex intersection into both ordered reference simplices. -/
theorem shared_ordered_embeddings (M : MappedMesh D) (i j : Fin M.n)
    (hcommon : (range (physicalVertex M i) ∩ range (physicalVertex M j)).Nonempty) :
    ∃ m : ℕ, ∃ η : Fin (m+1) ↪o Fin (d+1), ∃ θ : Fin (m+1) ↪o Fin (d+1),
      (∀ a, orderedPhysicalVertex M i (η a) = orderedPhysicalVertex M j (θ a)) ∧
      range (fun a => orderedPhysicalVertex M i (η a)) =
        range (physicalVertex M i) ∩ range (physicalVertex M j) := by
  obtain ⟨m, η, θ, hmatch, hrange⟩ := exists_shared_ordered_face_embeddings
    (physicalVertexRank M) (orderedPhysicalVertex M i) (orderedPhysicalVertex M j)
    (orderedPhysicalVertex_strictMono M i) (orderedPhysicalVertex_strictMono M j)
    (by simpa only [orderedPhysicalVertex_range] using hcommon)
  exact ⟨m, η, θ, hmatch, by simpa only [orderedPhysicalVertex_range] using hrange⟩

/-- Equality of actual forward images identifies reference subsets only
where the original chart is injective. No ambient injectivity is used. -/
theorem reference_sets_eq_of_image_eq (M : MappedMesh D) (i : Fin M.n)
    {S T : Set (E d)} (hS : S ⊆ (M.T i).refCell) (hT : T ⊆ (M.T i).refCell)
    (he : (M.T i).forward '' S = (M.T i).forward '' T) : S = T := by
  apply Set.Subset.antisymm
  · intro x hx
    have hy : (M.T i).forward x ∈ (M.T i).forward '' T := he ▸ mem_image_of_mem _ hx
    obtain ⟨y, hy, hxy⟩ := hy
    exact (forward_injOn M i (hT hy) (hS hx) hxy) ▸ hy
  · intro x hx
    have hy : (M.T i).forward x ∈ (M.T i).forward '' S := he.symm ▸ mem_image_of_mem _ hx
    obtain ⟨y, hy, hxy⟩ := hy
    exact (forward_injOn M i (hS hy) (hT hx) hxy) ▸ hy

/-- The common physical order gives the complete two old reference
faces and the same original affine vertex identification. -/
theorem shared_reference_embeddings (M : MappedMesh D) (hcompat : M.CompatibleMaps)
    (i j : Fin M.n) (hij : i ≠ j) (s t : Finset (Fin (d+1)))
    (hs : M.physicalFace i s = (M.T i).cell ∩ (M.T j).cell)
    (ht : M.physicalFace j t = (M.T i).cell ∩ (M.T j).cell)
    (A : E d →ᵃ[ℝ] E d)
    (hA : BijOn A (M.referenceFace i s) (M.referenceFace j t))
    (hmap : EqOn ((M.T j).forward ∘ A) (M.T i).forward (M.referenceFace i s))
    (hcommon : (range (physicalVertex M i) ∩ range (physicalVertex M j)).Nonempty) :
    ∃ m : ℕ, ∃ η θ : Fin (m+1) ↪o Fin (d+1),
      M.referenceFace i s = convexHull ℝ (range (fun a => orderedReferenceBasis M i (η a))) ∧
      M.referenceFace j t = convexHull ℝ (range (fun a => orderedReferenceBasis M j (θ a))) ∧
      (∀ a, A (orderedReferenceBasis M i (η a)) = orderedReferenceBasis M j (θ a)) := by
  obtain ⟨m, η, θ, hmatch, hη⟩ := shared_ordered_embeddings M i j hcommon
  have hθ : range (fun a => orderedPhysicalVertex M j (θ a)) =
      range (physicalVertex M i) ∩ range (physicalVertex M j) := by
    rw [show (fun a => orderedPhysicalVertex M j (θ a)) =
      (fun a => orderedPhysicalVertex M i (η a)) from funext (fun a => (hmatch a).symm)]
    exact hη
  have hsub (l : Fin M.n) {β : Type} (ζ : β → Fin (d+1)) :
      range (fun a => orderedReferenceBasis M l (ζ a)) ⊆ (M.T l).refCell := by
    rintro _ ⟨a, rfl⟩
    change orderedReferenceBasis M l (ζ a) ∈ (M.T l).refCell
    rw [orderedReferenceBasis_apply]
    exact reference_vertex_mem M l _
  have holdsub (l : Fin M.n) (u : Finset (Fin (d+1))) :
      M.vertices l '' (u : Set (Fin (d+1))) ⊆ (M.T l).refCell := by
    rintro _ ⟨a, ha, rfl⟩
    exact reference_vertex_mem M l a
  have hηset : range (fun a => orderedReferenceBasis M i (η a)) =
      M.vertices i '' (s : Set (Fin (d+1))) := by
    apply reference_sets_eq_of_image_eq M i (hsub i η) (holdsub i s)
    have hshared := shared_physical_vertices M hcompat i j hij s t hs ht
    calc
      _ = range (fun a => orderedPhysicalVertex M i (η a)) := by
        rw [← Set.range_comp']
        rfl
      _ = range (physicalVertex M i) ∩ range (physicalVertex M j) := hη
      _ = _ := by simpa only [physicalVertex, image_image, Function.comp_def] using hshared.symm
  have hθset : range (fun a => orderedReferenceBasis M j (θ a)) =
      M.vertices j '' (t : Set (Fin (d+1))) := by
    apply reference_sets_eq_of_image_eq M j (hsub j θ) (holdsub j t)
    have hshared := shared_physical_vertices M hcompat j i hij.symm t s
      (ht.trans (inter_comm _ _)) (hs.trans (inter_comm _ _))
    calc
      _ = range (fun a => orderedPhysicalVertex M j (θ a)) := by
        rw [← Set.range_comp']
        rfl
      _ = range (physicalVertex M i) ∩ range (physicalVertex M j) := hθ
      _ = _ := by
        simpa only [physicalVertex, image_image, Function.comp_def, inter_comm] using hshared.symm
  have hFi : M.referenceFace i s =
      convexHull ℝ (range (fun a => orderedReferenceBasis M i (η a))) := by
    rw [hηset]
    rfl
  have hFj : M.referenceFace j t =
      convexHull ℝ (range (fun a => orderedReferenceBasis M j (θ a))) := by
    rw [hθset]
    rfl
  refine ⟨m, η, θ, hFi, hFj, ?_⟩
  intro a
  have ha : orderedReferenceBasis M i (η a) ∈ M.referenceFace i s := by
    rw [hFi]
    exact subset_convexHull ℝ _ (mem_range_self a)
  apply forward_injOn M j (referenceFace_subset M j t (hA.mapsTo ha)) (hsub j θ (mem_range_self a))
  exact (hmap ha).trans (hmatch a)

end RitzPk.Completion.Geometry.FixedChart
