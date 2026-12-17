import RitzPk.Completion.Public.PolynomialPhysicalMesh
import RitzPk.Completion.Public.RegularSubdivisionCover
import RitzPk.Completion.Core.PolynomialGeometry
import RitzPk.Completion.Geometry.PersistentFixedRaw
import RitzMain.Geometry.SimplexFaceCut

/-! Exact reproduction on a selected ORIGINAL seam. A covering trace
map may be singular off its face. Use only the positive barycentric
support of the point, then reproduce every polynomial coordinate on
that raw face using the complete degree-q lattice. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open FullMappedNodal Set
open scoped Classical BigOperators

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

private theorem positive_face_image_aux {V ι : Type}
    [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (p b : AffineBasis ι ℝ V)
    (F : V →ᵃ[ℝ] V) (s : Set ι) {x : V}
    (hx : x ∈ convexHull ℝ (range p)) (hs : F x ∈ convexHull ℝ (b '' s))
    (hgood : ∀ i, 0 < p.coord i x → F (p i) ∈ convexHull ℝ (range b))
    (i : ι) (hi : 0 < p.coord i x) : F (p i) ∈ convexHull ℝ (b '' s) := by
  have hw : ∀ j, 0 ≤ p.coord j x := by
    simpa only [p.convexHull_eq_nonneg_coord,Set.mem_setOf_eq] using hx
  apply (mem_vertex_face_iff b s (F (p i))).mpr
  refine ⟨hgood i hi,?_⟩
  intro a ha
  let g := (b.coord a).comp F
  have hg : g x = 0 := coord_eq_zero_on_vertex_face b s hs ha
  have hn (j : ι) : 0 ≤ p.coord j x * g (p j) := by
    rcases (hw j).eq_or_lt with he | hj
    · rw [← he,zero_mul]
    · have h := hgood j hj
      rw [b.convexHull_eq_nonneg_coord] at h
      exact mul_nonneg hj.le (h a)
  have hsum : (∑ j, p.coord j x * g (p j)) = 0 :=
    (affine_apply_coord_sum p g x).symm.trans hg
  have hz : p.coord i x * g (p i) ≤ 0 :=
    (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)).trans_eq hsum
  have hzero : g (p i) = 0 := (mul_eq_zero.mp (le_antisymm hz (hn i))).resolve_left hi.ne'
  exact hzero

/-- No affine extension of the trace outside the parent facet is
required to remain in the old simplex. Zero-weight vertices may be
sent anywhere. -/
theorem positive_face_image (p b : AffineBasis (Fin (d+1)) ℝ (E d))
    (F : E d →ᵃ[ℝ] E d) (s : Set (Fin (d+1))) {x : E d}
    (hx : x ∈ convexHull ℝ (range p)) (hs : F x ∈ convexHull ℝ (b '' s))
    (hgood : ∀ i, 0 < p.coord i x → F (p i) ∈ convexHull ℝ (range b))
    (i : Fin (d+1)) (hi : 0 < p.coord i x) : F (p i) ∈ convexHull ℝ (b '' s) :=
  positive_face_image_aux p b F s hx hs hgood i hi

/-- Every point of the specified original parent, including all
intersections with other parents, has a child of that same parent. -/
theorem child_at_reference {R : FixedRealization Ω} (S : RawSubdivision R)
    (a : Fin R.mesh.n) {ξ : E d} (hξ : ξ ∈ (R.mesh.T a).refCell) :
    ∃ i, S.parent i = a ∧ ξ ∈ (S.mesh.T i).refCell := by
  let e := Homeomorph.refl (E d)
  have he : e '' (Ω : Set (E d)) = (Ω : Set (E d)) := Set.image_id _
  have hc := TransportedMeshRefinement.cover_of_containment (N := S.mesh)
    R.faceToFace e he S.parent (fun i x hx => ⟨x,S.physical_subset i hx,rfl⟩) a
  have hx : (R.mesh.T a).forward ξ ∈ e '' (R.mesh.T a).cell :=
    ⟨_,(R.mesh.T a).mapsForward hξ,rfl⟩
  rw [hc] at hx
  obtain ⟨i,hx⟩ := mem_iUnion.mp hx
  obtain ⟨hi,hx⟩ := mem_iUnion.mp hx
  have h := (S.mesh.T i).mapsInverse hx
  rw [S.inverse_eq,hi,(R.mesh.T a).leftInverse hξ] at h
  exact ⟨i,hi,h⟩

/-- Pull a selected face back along one reconstructed face and then
along one raw child. The resulting raw face can be lower dimensional. -/
theorem raw_trace_face {P : BoundaryPresentation Ω q} (T : ReconstructedBoundaryReference P)
    (S : RawSubdivision T.realization) (a : Fin P.count) (b : Fin (T.boundary.count a))
    (s : Finset (Fin (d+1))) {ξ : E d}
    (hξ : ξ ∈ T.realization.mesh.referenceFace (T.boundary.cell a b) (T.boundary.face a b))
    (hs : T.boundary.affine a b ξ ∈ P.realization.mesh.referenceFace (P.cell a) s) :
    ∃ (i : Fin S.mesh.n) (v : Finset (Fin (d+1))),
      S.parent i = T.boundary.cell a b ∧ ξ ∈ S.mesh.referenceFace i v ∧
      S.mesh.referenceFace i v ⊆
        T.realization.mesh.referenceFace (T.boundary.cell a b) (T.boundary.face a b) ∧
      MapsTo (T.boundary.affine a b) (S.mesh.referenceFace i v)
        (P.realization.mesh.referenceFace (P.cell a) s) := by
  let t := T.boundary.cell a b
  let f := T.boundary.face a b
  let A := T.boundary.affine a b
  let M := T.realization.mesh
  let N := P.realization.mesh
  obtain ⟨i,hi,hξi⟩ := child_at_reference S t (FixedChart.referenceFace_subset M t f hξ)
  let p := CompatibleNodal.referenceBasis S.mesh i
  let c := CompatibleNodal.referenceBasis M t
  let e := CompatibleNodal.referenceBasis N (P.cell a)
  have hfull : ξ ∈ convexHull ℝ (range p) := by
    exact (CompatibleNodal.referenceBasis_hull S.mesh i).symm.subset hξi
  have hpc : range p ⊆ convexHull ℝ (range c) := by
    refine Set.Subset.trans ?_ (CompatibleNodal.referenceBasis_hull M t).symm.subset
    rw [← hi]
    exact (subset_convexHull ℝ (range p)).trans
      ((CompatibleNodal.referenceBasis_hull S.mesh i).subset.trans (S.referenceInto i))
  have hv (j : Fin (d+1)) (hj : 0 < p.coord j ξ) : p j ∈ M.referenceFace t f :=
    vertex_mem_face_of_coord_pos c p (f : Set (Fin (d+1))) hpc hfull hξ hj
  have hw (j : Fin (d+1)) (hj : 0 < p.coord j ξ) :
      A (p j) ∈ convexHull ℝ (range e) := by
    apply (CompatibleNodal.referenceBasis_hull N (P.cell a)).symm.subset
    exact FixedChart.referenceFace_subset N (P.cell a) (P.face a)
      (T.boundary.referenceInside a b ⟨p j,hv j hj,rfl⟩)
  let v := Finset.univ.filter (fun j => 0 < p.coord j ξ)
  refine ⟨i,v,hi,?_,?_,?_⟩
  · apply (mem_vertex_face_iff p (v : Set (Fin (d+1))) _).mpr
    refine ⟨hfull,?_⟩
    intro j hj
    have hnon := hfull
    rw [p.convexHull_eq_nonneg_coord] at hnon
    exact le_antisymm (le_of_not_gt (fun h => hj
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩))) (hnon j)
  · apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨j,hj,rfl⟩
    exact hv j (Finset.mem_filter.mp hj).2
  · have hmaps : A '' convexHull ℝ (p '' (v : Set (Fin (d+1)))) ⊆
        convexHull ℝ (e '' (s : Set (Fin (d+1)))) := by
      rw [A.image_convexHull]
      apply convexHull_min _ (convex_convexHull ℝ _)
      rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
      exact positive_face_image p e A (s : Set (Fin (d+1))) hfull hs hw j
        (Finset.mem_filter.mp hj).2
    exact fun y hy => hmaps ⟨y,hy,rfl⟩

/-- Exactness of the full nodal map on a single raw face. -/
theorem nodal_exact_face (U : FixedRealization Ω) (hq : 0 < q) (i : Fin U.mesh.n)
    (v : Finset (Fin (d+1))) {ξ : E d} (hξ : ξ ∈ U.mesh.referenceFace i v)
    (hp : ∀ t : Fin d, ∃ p : totalDegreeSpace d q,
      EqOn (fun x => (U.mesh.T i).forward x t) p.val (U.mesh.referenceFace i v)) :
    nodal U.mesh q ((U.mesh.T i).forward ξ) = (U.mesh.T i).forward ξ := by
  rw [nodal_chart U hq i (FixedChart.referenceFace_subset U.mesh i v hξ)]
  ext t
  rw [poly_apply]
  obtain ⟨p,hp⟩ := hp t
  let c := CompatibleNodal.referenceBasis U.mesh i
  let u := fun a : BaryIndex d q => PolynomialNodal.physicalNode U.mesh i a t
  have he (a : BaryIndex d q) (ha : MassSupported v a) :
      u a = latticeEval c p a := hp (latticeNode_mem_face c hq v a ha)
  have h := latticeLift_face_congr c v u (latticeEval c p) he hξ
  rw [lattice_reproduce c hq p] at h
  exact h.trans (hp hξ).symm

set_option maxHeartbeats 1000000 in
theorem seam_fixed {p : ℕ} {P : BoundaryPresentation Ω p} (J : P.MixedJoins q)
    (T : ReconstructedBoundaryReference P) (hq : 0 < q) (S : RawSubdivision T.realization)
    (x : E d) (hx : x ∈ J.selected) : nodal S.mesh q x = x := by
  obtain ⟨A,hA,hselected⟩ := J.original
  rw [hselected] at hx
  obtain ⟨a,hx⟩ := mem_iUnion.mp hx
  obtain ⟨ha,hx⟩ := mem_iUnion.mp hx
  have hsub : P.realization.mesh.referenceFace (P.cell a.1) a.2 ⊆
      P.realization.mesh.referenceFace (P.cell a.1) (P.face a.1) := by
    apply convexHull_mono
    apply Set.image_mono
    intro v hv
    exact (Finset.ssubset_iff_subset_ne.mp (hA a ha)).1 hv
  have hin : P.realization.mesh.physicalFace (P.cell a.1) a.2 ⊆ J.selected := by
    rw [hselected]
    intro y hy
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,hy⟩⟩
  have hface : x ∈ P.realization.mesh.physicalFace (P.cell a.1) (P.face a.1) :=
    Set.image_mono hsub hx
  rw [← T.boundary.boundaryCover] at hface
  obtain ⟨b,ξ,hξ,he⟩ := mem_iUnion.mp hface
  let F := T.boundary.affine a.1 b
  have hF : F ξ ∈ P.realization.mesh.referenceFace (P.cell a.1) (P.face a.1) :=
    T.boundary.referenceInside a.1 b ⟨ξ,hξ,rfl⟩
  have hs : F ξ ∈ P.realization.mesh.referenceFace (P.cell a.1) a.2 := by
    obtain ⟨z,hz,hzx⟩ := hx
    let M := P.realization.mesh
    have heq : (M.T (P.cell a.1)).forward (F ξ) = (M.T (P.cell a.1)).forward z :=
      ((P.extension a.1).agrees hF).symm.trans
        ((T.boundary.wholeTrace a.1 b hξ).symm.trans (he.trans hzx.symm))
    have h := congrArg (M.T (P.cell a.1)).inverse heq
    rw [(M.T (P.cell a.1)).leftInverse (FixedChart.referenceFace_subset M _ _ hF),
      (M.T (P.cell a.1)).leftInverse (FixedChart.referenceFace_subset M _ _ hz)] at h
    rw [h]
    exact hz
  obtain ⟨i,v,hi,hv,hp,hm⟩ := raw_trace_face T S a.1 b a.2 hξ hs
  have he' : (S.mesh.T i).forward ξ = x := by rw [S.forward_eq,hi,he]
  rw [← he']
  apply nodal_exact_face S.realization hq i v hv
  intro t
  obtain ⟨u,hp',heq⟩ := J.exact a.1 a.2 (hA a ha) hin t
  refine ⟨⟨u ∘ F,totalDegree_comp_affine hp' F⟩,?_⟩
  intro y hy
  change (S.mesh.T i).forward y t = u (F y)
  rw [S.forward_eq,hi]
  exact (congrArg (fun z : E d => z t) (T.boundary.wholeTrace a.1 b (hp hy))).trans (heq (hm hy))

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
