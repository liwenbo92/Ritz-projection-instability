import RitzPk.Completion.Geometry.HybridFaceCuts
import RitzPk.Completion.Geometry.PersistentFixedRaw

/-!
# A conforming hybrid refinement in the original mapped coordinates

Use an arbitrary interior triangulation in each parent. Cut on the
original common face, apply its common trace theorem and restrict the
actual affine transition on the cut. Boundary fitting separately follows
from the fitted coarse cells and closed-face cuts. The parent cover,
fixed domain and actual stagewise nested spaces use the same child indices.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PersistentReference.Hybrid
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set
open FixedChart (referenceBasis_hull shared_physical_vertices physicalVertex reference_sets_eq_of_image_eq)
open FixedGrid (vertex_labels)
open scoped Classical
variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}
    {N : ℕ} {hN : 0 < N}
section Mixed
variable {M : MappedMesh D} {O : PersistentReference.Order M}

def referenceFace (G : Filling M O N hN)
    (a : Index G) (s : Finset (Fin (d+1))) : Set (E d) :=
  convexHull ℝ (fineBasis G a '' (s : Set (Fin (d+1))))

def physicalFace (G : Filling M O N hN)
    (a : Index G) (s : Finset (Fin (d+1))) : Set (E d) :=
  (M.T a.1).forward '' referenceFace G a s

theorem referenceFace_subset (G : Filling M O N hN)
    (a : Index G) (s : Finset (Fin (d+1))) :
    referenceFace G a s ⊆ carrier G a := by
  rw [← fineBasis_hull]
  exact convexHull_mono (image_subset_range _ _)

theorem raw_referenceFace (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN)
    (a : Index G) (s : Finset (Fin (d+1))) :
    (rawMesh R G).referenceFace (enumeration G a) s =
      referenceFace G a s := by
  rw [MappedMesh.referenceFace, raw_vertices] <;> rfl

theorem raw_physicalFace (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN)
    (a : Index G) (s : Finset (Fin (d+1))) :
    (rawMesh R G).physicalFace (enumeration G a) s =
      physicalFace G a s := by
  rw [MappedMesh.physicalFace, raw_referenceFace, raw_cell] <;> rfl

theorem referenceFace_empty (G : Filling M O N hN) (a : Index G) :
    referenceFace G a ∅ = ∅ := by simp [referenceFace]

theorem physicalFace_empty (G : Filling M O N hN) (a : Index G) :
    physicalFace G a ∅ = ∅ := by simp [physicalFace, referenceFace_empty]

/-- Actual compatible subfaces for every pair of fine cells. The empty
intersection is handled as the literal empty face on both sides. -/
theorem pair_faces (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN)
    (a b : Index G) :
    ∃ s t : Finset (Fin (d+1)), ∃ A : E d →ᵃ[ℝ] E d,
      (cell G a).cell ∩ (cell G b).cell =
        physicalFace G a s ∧
      (cell G a).cell ∩ (cell G b).cell =
        physicalFace G b t ∧
      BijOn A (referenceFace G a s) (referenceFace G b t) ∧
      EqOn ((R.mesh.T b.1).forward ∘ A) (R.mesh.T a.1).forward
        (referenceFace G a s) := by
  by_cases hne : ((cell G a).cell ∩ (cell G b).cell).Nonempty
  swap
  · have he : (cell G a).cell ∩ (cell G b).cell = ∅ :=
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
    have hp : (f : Set (E d)) ⊆ range (fineBasis G ⟨i, p⟩) := by
      rw [fineBasis, range_physicalTopCellBasis]
      exact Finset.inter_subset_left
    have hq : (f : Set (E d)) ⊆ range (fineBasis G ⟨i, q⟩) := by
      rw [fineBasis, range_physicalTopCellBasis]
      exact Finset.inter_subset_right
    obtain ⟨s, hs⟩ := vertex_labels (fineBasis G ⟨i, p⟩) f hp
    obtain ⟨t, ht⟩ := vertex_labels (fineBasis G ⟨i, q⟩) f hq
    have hfaces : referenceFace G ⟨i, p⟩ s =
        referenceFace G ⟨i, q⟩ t := by rw [referenceFace, referenceFace, hs, ht]
    have hinter : carrier G ⟨i, p⟩ ∩ carrier G ⟨i, q⟩ =
        referenceFace G ⟨i, p⟩ s := by
      rw [referenceFace, hs]
      simpa only [carrier, simplicialTopCellHull, f, Finset.coe_inter] using
        (G.complex i).convexHull_inter_convexHull p.property.1 q.property.1
    have hphysical : (cell G ⟨i, p⟩).cell ∩ (cell G ⟨i, q⟩).cell =
        physicalFace G ⟨i, p⟩ s := by
      change ((R.mesh.T i).forward '' _) ∩ ((R.mesh.T i).forward '' _) = _
      rw [← Host.chart_image_inter (R.mesh.T i)
        (carrier_subset G ⟨i, p⟩) (carrier_subset G ⟨i, q⟩), hinter] <;> rfl
    refine ⟨s, t, AffineMap.id ℝ (E d), hphysical, ?_, ?_, fun _ _ => rfl⟩
    · rw [hphysical, physicalFace, physicalFace, hfaces]
    · exact ⟨fun _ hx => hfaces ▸ hx, fun _ _ _ _ h => h,
        fun x hx => ⟨x, hfaces.symm ▸ hx, rfl⟩⟩
  · obtain ⟨s₀, t₀, hs₀, ht₀⟩ := R.faceToFace i j hij
    obtain ⟨A, hA, hmap⟩ := R.compatible i j hij s₀ t₀ hs₀.symm ht₀.symm
    have hpre := Grid.cross_intersection_preimage R O i j s₀ t₀ hs₀.symm A hA hmap
      (carrier_subset G ⟨i, p⟩) (carrier_subset G ⟨j, q⟩)
    have hcutne : {x | x ∈ carrier G ⟨i, p⟩ ∧
        x ∈ R.mesh.referenceFace i s₀ ∧ A x ∈ carrier G ⟨j, q⟩}.Nonempty := by
      have hn := hne
      change (((R.mesh.T i).forward '' carrier G ⟨i, p⟩) ∩
        ((R.mesh.T j).forward '' carrier G ⟨j, q⟩)).Nonempty at hn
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
    have hp : range (fineBasis G ⟨i, p⟩) ⊆
        convexHull ℝ (range (orderedReferenceBasis R.mesh O i)) := by
      rw [← affineBasisHull, orderedReferenceBasis_hull]
      exact fineBasis_range_subset G ⟨i, p⟩
    have hq : range (fineBasis G ⟨j, q⟩) ⊆
        convexHull ℝ (range (orderedReferenceBasis R.mesh O j)) := by
      rw [← affineBasisHull, orderedReferenceBasis_hull]
      exact fineBasis_range_subset G ⟨j, q⟩
    have sp := proper_shared R.mesh i j hij s₀ hs₀
    have tp := proper_shared R.mesh j i (Ne.symm hij) t₀ ((inter_comm _ _).trans ht₀)
    obtain ⟨s, t, hcut, hsub, hAt⟩ := compatible_cut_faces_of_trace
      (orderedReferenceBasis R.mesh O i) (orderedReferenceBasis R.mesh O j)
      (fineBasis G ⟨i, p⟩) (fineBasis G ⟨j, q⟩)
      η θ N hN A hvertices (by simpa only [← hFi] using hA.injOn) hp hq
      (by rw [← hFi]; exact trace_of_cut G ⟨i,p⟩ s₀ sp)
      (by rw [← hFj]; exact trace_of_cut G ⟨j,q⟩ t₀ tp)
      (by simpa only [← hFi, ← fineBasis_hull, affineBasisHull] using hcutne)
    have href : referenceFace G ⟨i, p⟩ s ⊆ R.mesh.referenceFace i s₀ := by
      simpa only [← hFi, referenceFace] using hsub
    have hphysical : (cell G ⟨i, p⟩).cell ∩ (cell G ⟨j, q⟩).cell =
        physicalFace G ⟨i, p⟩ s := by
      change ((R.mesh.T i).forward '' _) ∩ ((R.mesh.T j).forward '' _) = _
      rw [hpre]
      have he : {x | x ∈ carrier G ⟨i, p⟩ ∧
          x ∈ R.mesh.referenceFace i s₀ ∧ A x ∈ carrier G ⟨j, q⟩} =
          referenceFace G ⟨i, p⟩ s := by
        simpa only [← hFi, ← fineBasis_hull, affineBasisHull, referenceFace] using hcut
      rw [he] <;> rfl
    have hother : physicalFace G ⟨i, p⟩ s = physicalFace G ⟨j, q⟩ t := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨A y, hAt.mapsTo hy, hmap (href hy)⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨z, hz, hzy⟩ := hAt.surjOn hy
        exact ⟨z, hz, (hmap (href hz)).symm.trans (congrArg (R.mesh.T j).forward hzy)⟩
    exact ⟨s, t, A, hphysical, hphysical.trans hother, hAt,
      fun _ hx => hmap (href hx)⟩

/-- The same witnesses on the actual indices. Both conclusions below
factor through this one change of labels. -/
theorem raw_pair_faces (R : FixedRealization D) {O : PersistentReference.Order R.mesh}
    (G : Filling R.mesh O N hN) (i j : Fin (rawMesh R G).n) :
    ∃ s t : Finset (Fin (d+1)), ∃ A : E d →ᵃ[ℝ] E d,
      ((rawMesh R G).T i).cell ∩ ((rawMesh R G).T j).cell = (rawMesh R G).physicalFace i s ∧
      ((rawMesh R G).T i).cell ∩ ((rawMesh R G).T j).cell = (rawMesh R G).physicalFace j t ∧
      BijOn A ((rawMesh R G).referenceFace i s) ((rawMesh R G).referenceFace j t) ∧
      EqOn (((rawMesh R G).T j).forward ∘ A) ((rawMesh R G).T i).forward
        ((rawMesh R G).referenceFace i s) := by
  obtain ⟨a,rfl⟩ := (enumeration G).surjective i
  obtain ⟨b,rfl⟩ := (enumeration G).surjective j
  obtain ⟨s,t,A,hs,ht,hA,hmap⟩ := pair_faces R G a b
  refine ⟨s,t,A,?_⟩
  simp only [raw_cell,raw_physicalFace,raw_referenceFace]
  exact ⟨hs,ht,hA,hmap⟩

theorem raw_faceToFace (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN) :
    (rawMesh R G).FaceToFace := by
  intro i j _
  obtain ⟨s,t,_,hs,ht,_⟩ := raw_pair_faces R G i j
  exact ⟨s,t,hs,ht⟩

theorem raw_compatibleMaps (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN) :
    (rawMesh R G).CompatibleMaps := by
  intro i j _ s t hs ht
  obtain ⟨u,v,A,hu,hv,hA,hmap⟩ := raw_pair_faces R G i j
  have hsu : (rawMesh R G).referenceFace i s = (rawMesh R G).referenceFace i u :=
    reference_sets_eq_of_image_eq (rawMesh R G) i
      (FixedChart.referenceFace_subset _ _ _) (FixedChart.referenceFace_subset _ _ _)
      (hs.trans hu)
  have htv : (rawMesh R G).referenceFace j t = (rawMesh R G).referenceFace j v :=
    reference_sets_eq_of_image_eq (rawMesh R G) j
      (FixedChart.referenceFace_subset _ _ _) (FixedChart.referenceFace_subset _ _ _)
      (ht.trans hv)
  refine ⟨A, ?_⟩
  rw [hsu, htv]
  exact ⟨hA,hmap⟩

/-- Every original fitted boundary face is covered by actual fine
vertex subfaces, so boundary fitting survives on the same domain. -/
theorem raw_boundaryFitted (R : FixedRealization D) {O : PersistentReference.Order R.mesh} (G : Filling R.mesh O N hN) :
    (rawMesh R G).BoundaryFitted := by
  intro x hx
  obtain ⟨i, s₀, hxi, hs₀⟩ := R.boundaryFitted x hx
  obtain ⟨y, hy, rfl⟩ := hxi
  have hyref := FixedChart.referenceFace_subset R.mesh i s₀ hy
  rw [← referenceCover G i] at hyref
  obtain ⟨p, hyp⟩ := mem_iUnion.mp hyref
  let a : Index G := ⟨i, p⟩
  let b := fineBasis G a
  let F := R.mesh.referenceFace i s₀
  let sp := verticesOnSet b F
  have hb : range b ⊆ convexHull ℝ (range (FixedChart.referenceBasis R.mesh i)) := by
    rw [← affineBasisHull, referenceBasis_hull]
    exact fineBasis_range_subset G a
  have hcut : carrier G a ∩ F = convexHull ℝ (sp : Set (E d)) := by
    rw [← fineBasis_hull]
    exact cell_cut_eq_convexHull_verticesOnSet (FixedChart.referenceBasis R.mesh i)
      b (s₀ : Set (Fin (d+1))) hb
  have hspr : (sp : Set (E d)) ⊆ range b := by
    intro z hz
    rw [coe_verticesOnSet] at hz
    exact hz.1
  obtain ⟨s, hs⟩ := vertex_labels b sp hspr
  have hface : referenceFace G a s = carrier G a ∩ F := by
    rw [referenceFace, hs, hcut]
  refine ⟨enumeration G a, s, ?_, ?_⟩
  · rw [raw_physicalFace]
    exact ⟨y, hface.symm ▸ ⟨hyp, hy⟩, rfl⟩
  · rw [raw_physicalFace]
    rintro _ ⟨z, hz, rfl⟩
    apply hs₀
    exact ⟨z, (hface ▸ hz).2, rfl⟩

end Mixed

section Raw
variable (R : FixedRealization D) {O : PersistentReference.Order R.mesh}
    (G : Filling R.mesh O N hN)

/-- A whole physical partition with original coordinates throughout. -/
def rawFixedSubdivision : PersistentFixed.RawSubdivision R where
  mesh := rawMesh R G
  parent := rawParent R G
  referenceInto := raw_referenceInto R G
  forward_eq _ := rfl
  inverse_eq _ := rfl
  faceToFace := raw_faceToFace R G
  compatible := raw_compatibleMaps R G
  boundaryFitted := raw_boundaryFitted R G

@[simp] theorem rawFixedSubdivision_mesh :
    (rawFixedSubdivision R G).mesh = rawMesh R G := rfl

@[simp] theorem rawFixedSubdivision_parent (a : Index G) :
    (rawFixedSubdivision R G).parent (enumeration G a) = a.1 := raw_parent R G a

/-- Nested at any *one unchanged* local degree. -/
def rawFixedSubdivision_nesting (k : ℕ) :
    MappedSubdivision (fun _ => k) R.mesh.T (fun _ => k) (rawFixedSubdivision R G).mesh.T :=
  (rawFixedSubdivision R G).fixedRefinement.subdivision k

end Raw
end RitzPk.Completion.Geometry.PersistentReference.Hybrid
