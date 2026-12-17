import RitzPk.Completion.Public.PolynomialNodalSeams

/-!
# Contact of a raw child with one original piece

The preimage of a closed presented piece is a whole face of the
raw child, possibly empty. The affine transition between the two
original parents is used only on their common face. Its values on
zero-weight vertices need not lie in the target reference simplex.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry PersistentFixed Set CompatibleNodal
open scoped Classical BigOperators

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Finite closed faces. Neither codimension one nor a graph hypothesis
is needed for the contact calculation or for a fixed-domain projection. -/
structure ClosedFaces (Ω : TopologicalSpace.Opens (E d)) (q : ℕ) where
  realization : FixedRealization Ω
  count : ℕ
  cell : Fin count → Fin realization.mesh.n
  face : Fin count → Finset (Fin (d+1))
  cover : (⋃ i, realization.mesh.physicalFace (cell i) (face i)) = frontier (Ω : Set (E d))
  extension : ∀ i, RegularFaceExtension (realization.mesh.T (cell i))
    (realization.mesh.referenceFace (cell i) (face i)) q

namespace ClosedFaces

def ofPresentation (B : BoundaryPresentation Ω q) : ClosedFaces Ω q where
  realization := B.realization.toRegularRealization.toFixedRealization
  count := B.count
  cell := B.cell
  face := B.face
  cover := B.cover
  extension := B.extension

/-- Enumerate all faces from the finite old complex. Empty faces cost
nothing analytically and need no exclusion in the enumeration. -/
def ofBoundary (R : FixedRealization Ω)
    (reg : ∀ i s, R.mesh.physicalFace i s ⊆ frontier (Ω : Set (E d)) →
      RegularFaceExtension (R.mesh.T i) (R.mesh.referenceFace i s) q) :
    ClosedFaces Ω q := by
  classical
  let I := {a : Fin R.mesh.n × Finset (Fin (d+1)) //
    R.mesh.physicalFace a.1 a.2 ⊆ frontier (Ω : Set (E d))}
  let e := (Fintype.equivFin I).symm
  refine ⟨R,Fintype.card I,fun j => (e j).val.1,fun j => (e j).val.2,?_,
    fun j => reg _ _ (e j).property⟩
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (e i).property hi
  · intro x hx
    obtain ⟨i,s,hi,hs⟩ := R.boundaryFitted x hx
    let a : I := ⟨(i,s),hs⟩
    refine mem_iUnion.mpr ⟨e.symm a,?_⟩
    rw [e.apply_symm_apply]
    exact hi

def supplied (V : BoundaryRegularRealization Ω q) : ClosedFaces Ω q :=
  ofBoundary V.toRegularRealization.toFixedRealization V.boundaryRegular

def fromVolume (V : RegularRealization Ω q) : ClosedFaces Ω q :=
  ofBoundary V.toFixedRealization fun i s _ => {
    map := (V.mesh.T i).forward
    neighborhood := (V.regularCell i).neighborhood
    neighborhood_open := (V.regularCell i).neighborhood_open
    contains := (referenceFace_subset V.mesh i s).trans (V.regularCell i).contains
    regular := (V.regularCell i).regular
    agrees := fun _ _ => rfl }

variable (P : ClosedFaces Ω q)
  (S : RawSubdivision P.realization)
  (a : Fin P.count) (i : Fin S.mesh.n)

def contact : Set (E d) :=
  {x | x ∈ (S.mesh.T i).refCell ∧ (S.mesh.T i).forward x ∈
    P.realization.mesh.physicalFace (P.cell a) (P.face a)}

/-- Work in the coarse complex. In the same-parent case the transition
is the identity on the whole parent. -/
theorem transition (R : FixedRealization Ω) (j k : Fin R.mesh.n) :
    ∃ s : Finset (Fin (d+1)), ∃ A : E d →ᵃ[ℝ] E d,
      (∀ x ∈ (R.mesh.T j).refCell, (R.mesh.T j).forward x ∈ (R.mesh.T k).cell →
        x ∈ R.mesh.referenceFace j s) ∧
      MapsTo A (R.mesh.referenceFace j s) (R.mesh.T k).refCell ∧
      EqOn ((R.mesh.T k).forward ∘ A) (R.mesh.T j).forward (R.mesh.referenceFace j s) := by
  by_cases h : j = k
  · subst k
    refine ⟨Finset.univ,AffineMap.id ℝ (E d),?_,?_,fun _ _ => rfl⟩
    · intro x hx _
      simpa only [MappedMesh.referenceFace,Finset.coe_univ,Set.image_univ,R.mesh.refSimplex]
        using hx
    · exact fun _ hx => referenceFace_subset R.mesh j Finset.univ hx
  obtain ⟨s,t,hs,ht⟩ := R.faceToFace j k h
  obtain ⟨A,hA,he⟩ := R.compatible j k h s t hs.symm ht.symm
  refine ⟨s,A,?_,fun _ hx => referenceFace_subset R.mesh k t (hA.mapsTo hx),he⟩
  intro x hx hk
  have hy : (R.mesh.T j).forward x ∈ R.mesh.physicalFace j s := by
    rw [← hs]
    exact ⟨(R.mesh.T j).mapsForward hx,hk⟩
  obtain ⟨u,hu,heq⟩ := hy
  have hux := congrArg (R.mesh.T j).inverse heq
  rw [(R.mesh.T j).leftInverse (referenceFace_subset R.mesh j s hu),
    (R.mesh.T j).leftInverse hx] at hux
  exact hux ▸ hu

theorem contact_form :
    ∃ s : Finset (Fin (d+1)), ∃ A : E d →ᵃ[ℝ] E d,
      MapsTo A (P.realization.mesh.referenceFace (S.parent i) s)
        (P.realization.mesh.T (P.cell a)).refCell ∧
      EqOn ((P.realization.mesh.T (P.cell a)).forward ∘ A) (S.mesh.T i).forward
        (P.realization.mesh.referenceFace (S.parent i) s) ∧
      contact P S a i = (S.mesh.T i).refCell ∩
        (P.realization.mesh.referenceFace (S.parent i) s ∩
          A ⁻¹' (P.realization.mesh.referenceFace (P.cell a) (P.face a))) := by
  obtain ⟨s,A,hs,hA,he⟩ := transition P.realization
    (S.parent i) (P.cell a)
  have he' : EqOn ((P.realization.mesh.T (P.cell a)).forward ∘ A) (S.mesh.T i).forward
      (P.realization.mesh.referenceFace (S.parent i) s) := by
    rw [S.forward_eq]
    exact he
  refine ⟨s,A,hA,he',?_⟩
  ext x
  constructor
  · rintro ⟨hx,z,hz,hzx⟩
    have hz' := referenceFace_subset P.realization.mesh (P.cell a) (P.face a) hz
    have hxs : x ∈ P.realization.mesh.referenceFace (S.parent i) s := by
      apply hs x (S.referenceInto i hx)
      rw [S.forward_eq] at hzx
      rw [← hzx]
      exact (P.realization.mesh.T (P.cell a)).mapsForward hz'
    refine ⟨hx,hxs,?_⟩
    have hxz : (P.realization.mesh.T (P.cell a)).forward (A x) =
        (P.realization.mesh.T (P.cell a)).forward z := (he' hxs).trans hzx.symm
    have h := congrArg (P.realization.mesh.T (P.cell a)).inverse hxz
    rw [(P.realization.mesh.T (P.cell a)).leftInverse (hA hxs),
      (P.realization.mesh.T (P.cell a)).leftInverse hz'] at h
    change A x ∈ P.realization.mesh.referenceFace (P.cell a) (P.face a)
    rwa [h]
  · rintro ⟨hx,hxs,hA'⟩
    exact ⟨hx,A x,hA',he' hxs⟩

theorem raw_contact :
    Convex ℝ (contact P S a i) ∧
      ∃ A : E d →ᵃ[ℝ] E d,
        MapsTo A (contact P S a i) (P.realization.mesh.referenceFace (P.cell a) (P.face a)) ∧
        EqOn ((P.extension a).map ∘ A) (S.mesh.T i).forward (contact P S a i) := by
  obtain ⟨s,A,_,he,hform⟩ := contact_form P S a i
  have hcv : Convex ℝ (S.mesh.T i).refCell := by
    rw [S.mesh.refSimplex]
    exact convex_convexHull ℝ _
  have h1 : Convex ℝ (P.realization.mesh.referenceFace (S.parent i) s) :=
    convex_convexHull ℝ _
  have h2 : Convex ℝ (P.realization.mesh.referenceFace (P.cell a) (P.face a)) :=
    convex_convexHull ℝ _
  rw [hform]
  refine ⟨hcv.inter (h1.inter (h2.affine_preimage A)),A,fun _ hx => hx.2.2,?_⟩
  intro x hx
  exact ((P.extension a).agrees (show A x ∈
    P.realization.mesh.referenceFace (P.cell a) (P.face a) from hx.2.2)).trans (he hx.2.1)

set_option maxHeartbeats 1100000 in
/-- Apply positivity twice. First the support lies on the interface
between coarse parents. Then its image lies on the selected face of
the other parent. Neither step uses surjectivity of the affine map. -/
theorem contact_subset :
    contact P S a i ⊆ S.mesh.referenceFace i
      (Finset.univ.filter (fun j => physicalVertex S.mesh i j ∈
        P.realization.mesh.physicalFace (P.cell a) (P.face a))) := by
  obtain ⟨s,A,hA,he,hform⟩ := contact_form P S a i
  let M := P.realization.mesh
  let p := referenceBasis S.mesh i
  let c := referenceBasis M (S.parent i)
  let b := referenceBasis M (P.cell a)
  let v := Finset.univ.filter (fun j => physicalVertex S.mesh i j ∈
    M.physicalFace (P.cell a) (P.face a))
  intro x hx
  rw [hform] at hx
  have hfull : x ∈ convexHull ℝ (range p) :=
    (referenceBasis_hull S.mesh i).symm.subset hx.1
  have hpc : range p ⊆ convexHull ℝ (range c) :=
    (subset_convexHull ℝ (range p)).trans ((referenceBasis_hull S.mesh i).subset.trans
      ((S.referenceInto i).trans (referenceBasis_hull M (S.parent i)).symm.subset))
  have hs (j : Fin (d+1)) (hj : 0 < p.coord j x) :
      p j ∈ M.referenceFace (S.parent i) s :=
    vertex_mem_face_of_coord_pos c p (s : Set (Fin (d+1))) hpc hfull hx.2.1 hj
  have hgood (j : Fin (d+1)) (hj : 0 < p.coord j x) :
      A (p j) ∈ convexHull ℝ (range b) :=
    (referenceBasis_hull M (P.cell a)).symm.subset (hA (hs j hj))
  apply (mem_vertex_face_iff p (v : Set (Fin (d+1))) _).mpr
  refine ⟨hfull,?_⟩
  intro j hj
  have hnon := hfull
  rw [p.convexHull_eq_nonneg_coord] at hnon
  refine le_antisymm (le_of_not_gt ?_) (hnon j)
  intro hp
  have hb : A (p j) ∈ M.referenceFace (P.cell a) (P.face a) :=
    NodalImage.positive_face_image p b A (P.face a : Set (Fin (d+1))) (x := x)
      hfull hx.2.2 hgood j hp
  have hvertex : physicalVertex S.mesh i j ∈ M.physicalFace (P.cell a) (P.face a) :=
    ⟨A (p j),hb,he (hs j hp)⟩
  have hjv : j ∈ v := Finset.mem_filter.mpr ⟨Finset.mem_univ j,hvertex⟩
  exact hj hjv

theorem contact_eq :
    contact P S a i = S.mesh.referenceFace i
      (Finset.univ.filter (fun j => physicalVertex S.mesh i j ∈
        P.realization.mesh.physicalFace (P.cell a) (P.face a))) := by
  apply Set.Subset.antisymm (contact_subset P S a i)
  apply convexHull_min _ (raw_contact P S a i).1
  rintro _ ⟨j,hj,rfl⟩
  exact ⟨reference_vertex_mem S.mesh i j,(Finset.mem_filter.mp hj).2⟩

end ClosedFaces
end RitzPk.Completion.Public.PolynomialHistory
