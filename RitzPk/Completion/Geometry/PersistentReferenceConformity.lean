import RitzPk.Completion.Geometry.PersistentReferenceGrid
import RitzPk.Completion.Geometry.FixedGridFaceCuts

/-!
# Whole-face conformity for the supplied persistent order

Pairs in one original chart use its injection and the actual simplicial
complex. Pairs in different charts use the original complete shared
face, the supplied common physical vertex order, and the same lower ordered
grid. The original affine face identification is restricted to the
actual resulting fine subfaces. Boundary fitting is proved by cutting
a fine reference simplex with the original fitted boundary face.
All physical carriers and forward maps are those of rawMesh.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference.Grid
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set
open FixedChart
open FixedGrid (compatible_cut_faces vertex_labels)
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

def fineBasis (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) (a : Index M O N hN) :
    AffineBasis (Fin (d+1)) ℝ (E d) :=
  physicalTopCellBasis (referenceMesh M O a.1 N hN).complex a.2

theorem fineBasis_hull (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) (a : Index M O N hN) :
    affineBasisHull (fineBasis M O N hN a) = carrier M O N hN a := by
  simp only [fineBasis, affineBasisHull, carrier,
    range_physicalTopCellBasis, simplicialTopCellHull]

theorem fineBasis_range_subset (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) (a : Index M O N hN) :
    range (fineBasis M O N hN a) ⊆ (M.T a.1).refCell := by
  intro x hx
  apply carrier_subset M O N hN a
  rw [← fineBasis_hull]
  exact subset_convexHull ℝ _ hx

theorem fineBasis_grid_face (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) (a : Index M O N hN) :
    basisCellVertices (fineBasis M O N hN a) ∈
      (macroGridComplex (orderedReferenceBasis M O a.1) N hN).faces := by
  have he : basisCellVertices (fineBasis M O N hN a) = a.2.val := by
    apply Finset.coe_injective
    rw [coe_basisCellVertices, fineBasis, range_physicalTopCellBasis]
  rw [he]
  exact a.2.property.1

def referenceFace (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N)
    (a : Index M O N hN) (s : Finset (Fin (d+1))) : Set (E d) :=
  convexHull ℝ (fineBasis M O N hN a '' (s : Set (Fin (d+1))))

def physicalFace (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N)
    (a : Index M O N hN) (s : Finset (Fin (d+1))) : Set (E d) :=
  (M.T a.1).forward '' referenceFace M O N hN a s

theorem referenceFace_subset (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N)
    (a : Index M O N hN) (s : Finset (Fin (d+1))) :
    referenceFace M O N hN a s ⊆ carrier M O N hN a := by
  rw [← fineBasis_hull]
  exact convexHull_mono (image_subset_range _ _)

theorem raw_referenceFace (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N)
    (a : Index R.mesh O N hN) (s : Finset (Fin (d+1))) :
    (rawMesh R O N hN).referenceFace (enumeration R.mesh O N hN a) s =
      referenceFace R.mesh O N hN a s := by
  change convexHull ℝ (fineBasis R.mesh O N hN ((enumeration R.mesh O N hN).symm
    (enumeration R.mesh O N hN a)) '' (s : Set (Fin (d+1)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem raw_physicalFace (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N)
    (a : Index R.mesh O N hN) (s : Finset (Fin (d+1))) :
    (rawMesh R O N hN).physicalFace (enumeration R.mesh O N hN a) s =
      physicalFace R.mesh O N hN a s := by
  rw [MappedMesh.physicalFace, raw_referenceFace]
  simp only [rawMesh, Equiv.symm_apply_apply, cell, Host.restrictCell, physicalFace]

theorem referenceFace_empty (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) (a : Index M O N hN) :
    referenceFace M O N hN a ∅ = ∅ := by simp [referenceFace]

theorem physicalFace_empty (M : MappedMesh D) (O : PersistentReference.Order M) (N : ℕ) (hN : 0 < N) (a : Index M O N hN) :
    physicalFace M O N hN a ∅ = ∅ := by simp [physicalFace, referenceFace_empty]

/-- The exact preimage of a cross-parent physical intersection uses the
original face map only on its actual complete reference face. -/
theorem cross_intersection_preimage (R : FixedRealization D) (O : PersistentReference.Order R.mesh)
    (i j : Fin R.mesh.n) (s t : Finset (Fin (d+1)))
    (hs : R.mesh.physicalFace i s = (R.mesh.T i).cell ∩ (R.mesh.T j).cell)
    (A : E d →ᵃ[ℝ] E d)
    (hA : BijOn A (R.mesh.referenceFace i s) (R.mesh.referenceFace j t))
    (hmap : EqOn ((R.mesh.T j).forward ∘ A) (R.mesh.T i).forward
      (R.mesh.referenceFace i s))
    {P Q : Set (E d)} (hP : P ⊆ (R.mesh.T i).refCell) (hQ : Q ⊆ (R.mesh.T j).refCell) :
    ((R.mesh.T i).forward '' P) ∩ ((R.mesh.T j).forward '' Q) =
      (R.mesh.T i).forward '' {x | x ∈ P ∧ x ∈ R.mesh.referenceFace i s ∧ A x ∈ Q} := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, z, hz, hzy⟩
    have hxphysical : (R.mesh.T i).forward x ∈ R.mesh.physicalFace i s := by
      rw [hs]
      exact ⟨(R.mesh.T i).mapsForward (hP hx), hzy ▸ (R.mesh.T j).mapsForward (hQ hz)⟩
    obtain ⟨w, hw, hwx⟩ := hxphysical
    have hwx' : w = x := forward_injOn R.mesh i
      (FixedChart.referenceFace_subset R.mesh i s hw) (hP hx) hwx
    have hxface : x ∈ R.mesh.referenceFace i s := hwx' ▸ hw
    have hAxz : A x = z := forward_injOn R.mesh j
      (FixedChart.referenceFace_subset R.mesh j t (hA.mapsTo hxface)) (hQ hz)
      ((hmap hxface).trans hzy.symm)
    exact ⟨x, ⟨hx, hxface, hAxz.symm ▸ hz⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hxface, hAx⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, A x, hAx, hmap hxface⟩

/-- Actual compatible subfaces for every pair of fine cells. The empty
intersection is handled as the literal empty face on both sides. -/
theorem pair_faces (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N)
    (a b : Index R.mesh O N hN) :
    ∃ s t : Finset (Fin (d+1)), ∃ A : E d →ᵃ[ℝ] E d,
      (cell R.mesh O N hN a).cell ∩ (cell R.mesh O N hN b).cell =
        physicalFace R.mesh O N hN a s ∧
      (cell R.mesh O N hN a).cell ∩ (cell R.mesh O N hN b).cell =
        physicalFace R.mesh O N hN b t ∧
      BijOn A (referenceFace R.mesh O N hN a s) (referenceFace R.mesh O N hN b t) ∧
      EqOn ((R.mesh.T b.1).forward ∘ A) (R.mesh.T a.1).forward
        (referenceFace R.mesh O N hN a s) := by
  by_cases hne : ((cell R.mesh O N hN a).cell ∩ (cell R.mesh O N hN b).cell).Nonempty
  swap
  · have he : (cell R.mesh O N hN a).cell ∩ (cell R.mesh O N hN b).cell = ∅ :=
      not_nonempty_iff_eq_empty.mp hne
    refine ⟨∅, ∅, AffineMap.id ℝ (E d), ?_, ?_, ?_, ?_⟩
    · rw [physicalFace_empty, he]
    · rw [physicalFace_empty, he]
    · rw [referenceFace_empty, referenceFace_empty]
      exact ⟨fun _ hx => hx.elim, fun _ hx => hx.elim, fun _ hx => hx.elim⟩
    · rw [referenceFace_empty]
      exact fun _ hx => hx.elim
  rcases a with ⟨i, p⟩
  rcases b with ⟨j, q⟩
  by_cases hij : i = j
  · subst j
    let f := p.val ∩ q.val
    have hp : (f : Set (E d)) ⊆ range (fineBasis R.mesh O N hN ⟨i, p⟩) := by
      rw [fineBasis, range_physicalTopCellBasis]
      exact Finset.inter_subset_left
    have hq : (f : Set (E d)) ⊆ range (fineBasis R.mesh O N hN ⟨i, q⟩) := by
      rw [fineBasis, range_physicalTopCellBasis]
      exact Finset.inter_subset_right
    obtain ⟨s, hs⟩ := vertex_labels (fineBasis R.mesh O N hN ⟨i, p⟩) f hp
    obtain ⟨t, ht⟩ := vertex_labels (fineBasis R.mesh O N hN ⟨i, q⟩) f hq
    have hfaces : referenceFace R.mesh O N hN ⟨i, p⟩ s =
        referenceFace R.mesh O N hN ⟨i, q⟩ t := by rw [referenceFace, referenceFace, hs, ht]
    have hinter : carrier R.mesh O N hN ⟨i, p⟩ ∩ carrier R.mesh O N hN ⟨i, q⟩ =
        referenceFace R.mesh O N hN ⟨i, p⟩ s := by
      rw [referenceFace, hs]
      simpa only [carrier, simplicialTopCellHull, f, Finset.coe_inter] using
        (referenceMesh R.mesh O i N hN).complex.convexHull_inter_convexHull p.property.1 q.property.1
    have hphysical : (cell R.mesh O N hN ⟨i, p⟩).cell ∩ (cell R.mesh O N hN ⟨i, q⟩).cell =
        physicalFace R.mesh O N hN ⟨i, p⟩ s := by
      change ((R.mesh.T i).forward '' _) ∩ ((R.mesh.T i).forward '' _) = _
      rw [← Host.chart_image_inter (R.mesh.T i)
        (carrier_subset R.mesh O N hN ⟨i, p⟩) (carrier_subset R.mesh O N hN ⟨i, q⟩), hinter]
      rfl
    refine ⟨s, t, AffineMap.id ℝ (E d), hphysical, ?_, ?_, fun _ _ => rfl⟩
    · rw [hphysical, physicalFace, physicalFace, hfaces]
    · exact ⟨fun _ hx => hfaces ▸ hx, fun _ _ _ _ h => h,
        fun x hx => ⟨x, hfaces.symm ▸ hx, rfl⟩⟩
  · obtain ⟨s₀, t₀, hs₀, ht₀⟩ := R.faceToFace i j hij
    obtain ⟨A, hA, hmap⟩ := R.compatible i j hij s₀ t₀ hs₀.symm ht₀.symm
    have hpre := cross_intersection_preimage R O i j s₀ t₀ hs₀.symm A hA hmap
      (carrier_subset R.mesh O N hN ⟨i, p⟩) (carrier_subset R.mesh O N hN ⟨j, q⟩)
    have hcutne : {x | x ∈ carrier R.mesh O N hN ⟨i, p⟩ ∧
        x ∈ R.mesh.referenceFace i s₀ ∧ A x ∈ carrier R.mesh O N hN ⟨j, q⟩}.Nonempty := by
      have hn := hne
      change (((R.mesh.T i).forward '' carrier R.mesh O N hN ⟨i, p⟩) ∩
        ((R.mesh.T j).forward '' carrier R.mesh O N hN ⟨j, q⟩)).Nonempty at hn
      rw [hpre] at hn
      exact hn.of_image
    have hcommon : (range (physicalVertex R.mesh i) ∩ range (physicalVertex R.mesh j)).Nonempty := by
      obtain ⟨x, _, hx, _⟩ := hcutne
      have hsne : (R.mesh.vertices i '' (s₀ : Set (Fin (d+1)))).Nonempty :=
        convexHull_nonempty_iff.mp ⟨x, hx⟩
      obtain ⟨y, a, ha, rfl⟩ := hsne
      have hpv : physicalVertex R.mesh i a ∈ physicalVertex R.mesh i '' (s₀ : Set (Fin (d+1))) :=
        mem_image_of_mem _ ha
      rw [shared_physical_vertices R.mesh R.compatible i j hij s₀ t₀ hs₀.symm ht₀.symm] at hpv
      exact ⟨_, hpv⟩
    obtain ⟨m, η, θ, hFi, hFj, hvertices⟩ := shared_reference_embeddings
      R.mesh O R.compatible i j hij s₀ t₀ hs₀.symm ht₀.symm A hA hmap hcommon
    have hp : range (fineBasis R.mesh O N hN ⟨i, p⟩) ⊆
        convexHull ℝ (range (orderedReferenceBasis R.mesh O i)) := by
      rw [← affineBasisHull, orderedReferenceBasis_hull]
      exact fineBasis_range_subset R.mesh O N hN ⟨i, p⟩
    have hq : range (fineBasis R.mesh O N hN ⟨j, q⟩) ⊆
        convexHull ℝ (range (orderedReferenceBasis R.mesh O j)) := by
      rw [← affineBasisHull, orderedReferenceBasis_hull]
      exact fineBasis_range_subset R.mesh O N hN ⟨j, q⟩
    obtain ⟨s, t, hcut, hsub, hAt⟩ := compatible_cut_faces
      (orderedReferenceBasis R.mesh O i) (orderedReferenceBasis R.mesh O j)
      (fineBasis R.mesh O N hN ⟨i, p⟩) (fineBasis R.mesh O N hN ⟨j, q⟩)
      η θ N hN A hvertices (by simpa only [← hFi] using hA.injOn) hp hq
      (fineBasis_grid_face R.mesh O N hN ⟨i, p⟩) (fineBasis_grid_face R.mesh O N hN ⟨j, q⟩)
      (by simpa only [← hFi, ← fineBasis_hull, affineBasisHull] using hcutne)
    have href : referenceFace R.mesh O N hN ⟨i, p⟩ s ⊆ R.mesh.referenceFace i s₀ := by
      simpa only [← hFi, referenceFace] using hsub
    have hphysical : (cell R.mesh O N hN ⟨i, p⟩).cell ∩ (cell R.mesh O N hN ⟨j, q⟩).cell =
        physicalFace R.mesh O N hN ⟨i, p⟩ s := by
      change ((R.mesh.T i).forward '' _) ∩ ((R.mesh.T j).forward '' _) = _
      rw [hpre]
      have he : {x | x ∈ carrier R.mesh O N hN ⟨i, p⟩ ∧
          x ∈ R.mesh.referenceFace i s₀ ∧ A x ∈ carrier R.mesh O N hN ⟨j, q⟩} =
          referenceFace R.mesh O N hN ⟨i, p⟩ s := by
        simpa only [← hFi, ← fineBasis_hull, affineBasisHull, referenceFace] using hcut
      rw [he]
      rfl
    have hother : physicalFace R.mesh O N hN ⟨i, p⟩ s = physicalFace R.mesh O N hN ⟨j, q⟩ t := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨A y, hAt.mapsTo hy, hmap (href hy)⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨z, hz, hzy⟩ := hAt.surjOn hy
        exact ⟨z, hz, (hmap (href hz)).symm.trans (congrArg (R.mesh.T j).forward hzy)⟩
    exact ⟨s, t, A, hphysical, hphysical.trans hother, hAt,
      fun _ hx => hmap (href hx)⟩

theorem raw_faceToFace (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N) :
    (rawMesh R O N hN).FaceToFace := by
  intro i j hij
  let a := (enumeration R.mesh O N hN).symm i
  let b := (enumeration R.mesh O N hN).symm j
  obtain ⟨s, t, A, hs, ht, hA, hmap⟩ := pair_faces R O N hN a b
  refine ⟨s, t, ?_, ?_⟩
  · simpa only [← raw_physicalFace, a, b, Equiv.apply_symm_apply] using! hs
  · simpa only [← raw_physicalFace, a, b, Equiv.apply_symm_apply] using! ht

theorem raw_compatibleMaps (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N) :
    (rawMesh R O N hN).CompatibleMaps := by
  intro i j hij s t hs ht
  let a := (enumeration R.mesh O N hN).symm i
  let b := (enumeration R.mesh O N hN).symm j
  obtain ⟨u, v, A, hu, hv, hA, hmap⟩ := pair_faces R O N hN a b
  have hu' : (rawMesh R O N hN).physicalFace i u =
      ((rawMesh R O N hN).T i).cell ∩ ((rawMesh R O N hN).T j).cell := by
    simpa only [← raw_physicalFace, a, b, Equiv.apply_symm_apply] using! hu.symm
  have hv' : (rawMesh R O N hN).physicalFace j v =
      ((rawMesh R O N hN).T i).cell ∩ ((rawMesh R O N hN).T j).cell := by
    simpa only [← raw_physicalFace, a, b, Equiv.apply_symm_apply] using! hv.symm
  have hsu : (rawMesh R O N hN).referenceFace i s = (rawMesh R O N hN).referenceFace i u :=
    reference_sets_eq_of_image_eq (rawMesh R O N hN) i
      (FixedChart.referenceFace_subset _ _ _) (FixedChart.referenceFace_subset _ _ _)
      (hs.trans hu'.symm)
  have htv : (rawMesh R O N hN).referenceFace j t = (rawMesh R O N hN).referenceFace j v :=
    reference_sets_eq_of_image_eq (rawMesh R O N hN) j
      (FixedChart.referenceFace_subset _ _ _) (FixedChart.referenceFace_subset _ _ _)
      (ht.trans hv'.symm)
  refine ⟨A, ?_, ?_⟩
  · rw [hsu, htv]
    simpa only [← raw_referenceFace, a, b, Equiv.apply_symm_apply] using! hA
  · rw [hsu]
    simpa only [← raw_referenceFace, a, b, Equiv.apply_symm_apply] using! hmap

/-- Every original fitted boundary face is covered by actual fine
vertex subfaces, so boundary fitting survives on the same domain. -/
theorem raw_boundaryFitted (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N) :
    (rawMesh R O N hN).BoundaryFitted := by
  intro x hx
  obtain ⟨i, s₀, hxi, hs₀⟩ := R.boundaryFitted x hx
  obtain ⟨y, hy, rfl⟩ := hxi
  have hyref := FixedChart.referenceFace_subset R.mesh i s₀ hy
  rw [← referenceCover R.mesh O i N hN] at hyref
  obtain ⟨p, hyp⟩ := mem_iUnion.mp hyref
  let a : Index R.mesh O N hN := ⟨i, p⟩
  let b := fineBasis R.mesh O N hN a
  let F := R.mesh.referenceFace i s₀
  let sp := verticesOnSet b F
  have hb : range b ⊆ convexHull ℝ (range (FixedChart.referenceBasis R.mesh i)) := by
    rw [← affineBasisHull, referenceBasis_hull]
    exact fineBasis_range_subset R.mesh O N hN a
  have hcut : carrier R.mesh O N hN a ∩ F = convexHull ℝ (sp : Set (E d)) := by
    rw [← fineBasis_hull]
    exact cell_cut_eq_convexHull_verticesOnSet (FixedChart.referenceBasis R.mesh i)
      b (s₀ : Set (Fin (d+1))) hb
  have hspr : (sp : Set (E d)) ⊆ range b := by
    intro z hz
    rw [coe_verticesOnSet] at hz
    exact hz.1
  obtain ⟨s, hs⟩ := vertex_labels b sp hspr
  have hface : referenceFace R.mesh O N hN a s = carrier R.mesh O N hN a ∩ F := by
    rw [referenceFace, hs, hcut]
  refine ⟨enumeration R.mesh O N hN a, s, ?_, ?_⟩
  · rw [raw_physicalFace]
    exact ⟨y, hface.symm ▸ ⟨hyp, hy⟩, rfl⟩
  · rw [raw_physicalFace]
    rintro _ ⟨z, hz, rfl⟩
    apply hs₀
    exact ⟨z, (hface ▸ hz).2, rfl⟩

/-- A complete actual original-map refinement at this one resolution.
No statement about another resolution or density is hidden here. -/
def rawFixedRefinement (R : FixedRealization D) (O : PersistentReference.Order R.mesh) (N : ℕ) (hN : 0 < N) :
    FixedRefinement R (rawMesh R O N hN) where
  parent := rawParent R O N hN
  reference := fun _ => AffineMap.id ℝ (E d)
  referenceInto := raw_referenceInto R O N hN
  forwardIdentity := raw_unchanged R O N hN
  faceToFace := raw_faceToFace R O N hN
  compatible := raw_compatibleMaps R O N hN
  boundaryFitted := raw_boundaryFitted R O N hN

end RitzPk.Completion.Geometry.PersistentReference.Grid
