import RitzPk.Completion.Public.PolynomialNodalSeams
import RitzPk.Completion.Geometry.CutCodimFace

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open PolynomialHistory.NodalImage Set Filter
open scoped Classical Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace VolumeTrace

/-- If a closed part misses x, a short segment from x towards *any*
point of the convex carrier stays in the remaining piece. The two
segment points put that direction in the affine span of the piece. -/
theorem discard_piece {K C H : Set (E d)} (hc : Convex ℝ K) (hC : IsClosed C)
    (hH : H ⊆ K) (hcover : K ⊆ C ∪ H)
    (hkeep : H.Nonempty → affineSpan ℝ H = affineSpan ℝ K → H ⊆ C) :
    K ⊆ C := by
  intro x hx
  by_contra hxc
  have hxH := (hcover hx).resolve_left hxc
  apply hxc
  suffices he : affineSpan ℝ H = affineSpan ℝ K from hkeep ⟨x,hxH⟩ he hxH
  apply le_antisymm (affineSpan_mono ℝ hH)
  apply affineSpan_le.mpr
  intro z hz
  change z ∈ affineSpan ℝ H
  have hray : Tendsto (fun t : ℝ => x+t • (z-x)) (𝓝[>] 0) (𝓝 x) := by
    have h : ContinuousAt (fun t : ℝ => x+t • (z-x)) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa only [zero_smul,add_zero] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ x+t • (z-x) ∉ C := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      hray.eventually (hC.isOpen_compl.mem_nhds (show x ∈ Cᶜ from hxc))]
      with t ht ht' htC
    exact ⟨ht,ht',htC⟩
  obtain ⟨t,ht,ht',htC⟩ := hnear.exists
  have htK : x+t • (z-x) ∈ K := by
    rw [show x+t • (z-x) = (1-t) • x + t • z by
      simp only [sub_smul,one_smul,smul_sub]
      abel]
    exact hc hx hz (sub_nonneg.mpr ht'.le) ht.le (by ring)
  have hyH := (hcover htK).resolve_left htC
  have hxs : x ∈ affineSpan ℝ H := mem_affineSpan ℝ hxH
  have hys : x+t • (z-x) ∈ affineSpan ℝ H := mem_affineSpan ℝ hyH
  have h := (affineSpan ℝ H).smul_vsub_vadd_mem t⁻¹ hys hxs hxs
  simpa only [vsub_eq_sub,vadd_eq_add,add_sub_cancel_left,inv_smul_smul₀ ht.ne',
    sub_add_cancel] using h

theorem prune {I : Type} [Fintype I] {K B : Set (E d)}
    (hc : Convex ℝ K) (hB : IsClosed B) (F : I → Set (E d))
    (hclosed : ∀ i, IsClosed (F i)) (hsub : ∀ i, F i ⊆ K)
    (hcover : K ⊆ ⋃ i, F i)
    (hkeep : ∀ i, (F i).Nonempty → affineSpan ℝ (F i) = affineSpan ℝ K → F i ⊆ B) :
    K ⊆ B := by
  suffices h : ∀ u : Finset I, K ⊆ B ∪ (⋃ i ∈ u, F i) → K ⊆ B by
    apply h Finset.univ
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hx)
    exact Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨Finset.mem_univ i,hi⟩⟩)
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro h
    simpa using h
  | @insert i u _ ih =>
    intro h
    have hrest : IsClosed (B ∪ ⋃ j ∈ u, F j) :=
      hB.union (isClosed_iUnion_of_finite (fun j =>
        isClosed_iUnion_of_finite (fun _ => hclosed j)))
    apply ih
    apply discard_piece hc hrest (hsub i)
    · intro x hx
      rcases h hx with hB' | hU
      · exact Or.inl (Or.inl hB')
      obtain ⟨j,hj⟩ := mem_iUnion.mp hU
      obtain ⟨hj,hxj⟩ := mem_iUnion.mp hj
      rcases Finset.mem_insert.mp hj with he | hj
      · subst j
        exact Or.inr hxj
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hxj⟩⟩))
    · exact fun hn he x hx => Or.inl (hkeep i hn he hx)

variable (P : BoundaryPresentation Ω q)
    (S : RawSubdivision P.realization.toRegularRealization.toFixedRealization)
    (a : Fin P.count)

abbrev parentFace := P.realization.mesh.referenceFace (P.cell a) (P.face a)

abbrev Index := {v : Fin S.mesh.n × Finset (Fin (d+1)) //
  S.parent v.1 = P.cell a ∧ S.mesh.referenceFace v.1 v.2 ⊆ parentFace P a}

abbrev Full := {i : Index P S a // i.val.2.card = d}

def piece (i : Index P S a) := S.mesh.referenceFace i.val.1 i.val.2

theorem piece_closed (i : Index P S a) : IsClosed (piece P S a i) :=
  ((i.val.2.finite_toSet.image (S.mesh.vertices i.val.1)).isCompact_convexHull ℝ).isClosed

/-- Retain precisely the parent label even at shared points. -/
theorem cover : parentFace P a ⊆ ⋃ i, piece P S a i := by
  intro ξ hξ
  let M := P.realization.mesh
  let t := P.cell a
  let f := P.face a
  obtain ⟨i,hi,hξi⟩ := child_at_reference S t (FixedChart.referenceFace_subset M t f hξ)
  let p := CompatibleNodal.referenceBasis S.mesh i
  let b := CompatibleNodal.referenceBasis M t
  have hfull : ξ ∈ convexHull ℝ (range p) :=
    (CompatibleNodal.referenceBasis_hull S.mesh i).symm.subset hξi
  have hpb : range p ⊆ convexHull ℝ (range b) := by
    refine Set.Subset.trans ?_ (CompatibleNodal.referenceBasis_hull M t).symm.subset
    change range p ⊆ (M.T t).refCell
    rw [← hi]
    exact (subset_convexHull ℝ (range p)).trans
      ((CompatibleNodal.referenceBasis_hull S.mesh i).subset.trans (S.referenceInto i))
  let v := Finset.univ.filter (fun j => 0 < p.coord j ξ)
  have hsub : S.mesh.referenceFace i v ⊆ parentFace P a := by
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨j,hj,rfl⟩
    exact vertex_mem_face_of_coord_pos b p (f : Set (Fin (d+1))) hpb hfull hξ
      (Finset.mem_filter.mp hj).2
  refine mem_iUnion.mpr ⟨⟨(i,v),hi,hsub⟩,?_⟩
  apply (mem_vertex_face_iff p (v : Set (Fin (d+1))) _).mpr
  refine ⟨hfull,?_⟩
  intro j hj
  rw [p.convexHull_eq_nonneg_coord] at hfull
  exact le_antisymm (le_of_not_gt (fun h => hj
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j,h⟩))) (hfull j)

theorem nonempty_indices (M : MappedMesh Ω) (i : Fin M.n) (s : Finset (Fin (d+1)))
    (hne : (M.referenceFace i s).Nonempty) : s.Nonempty := by
  by_contra h
  have he := Finset.not_nonempty_iff_eq_empty.mp h
  obtain ⟨x,hx⟩ := hne
  simp [MappedMesh.referenceFace,he] at hx

theorem full_cover : parentFace P a ⊆ ⋃ i : Full P S a, piece P S a i.val := by
  refine prune (convex_convexHull ℝ _)
    (isClosed_iUnion_of_finite (fun i : Full P S a => piece_closed P S a i.val))
    (piece P S a) (piece_closed P S a) (fun i => i.property.2) (cover P S a) ?_
  intro i hn he
  have hn' : (parentFace P a).Nonempty := hn.mono i.property.2
  have hp := nonempty_indices P.realization.mesh (P.cell a) (P.face a) hn'
  have hi := nonempty_indices S.mesh i.val.1 i.val.2 hn
  have hdim := (cut_reference_face_data S.realization i.val.1 i.val.2 hi).2.1
  have hpar := (cut_reference_face_data P.realization.toRegularRealization.toFixedRealization
    (P.cell a) (P.face a) hp).2.1
  change Module.finrank ℝ (vectorSpan ℝ (piece P S a i)) = i.val.2.card-1 at hdim
  change Module.finrank ℝ (vectorSpan ℝ (parentFace P a)) = (P.face a).card-1 at hpar
  rw [← direction_affineSpan,he,direction_affineSpan,hpar] at hdim
  have heq : i.val.2.card = d := by
    have h1 := Finset.card_pos.mpr hi
    have h2 := Finset.card_pos.mpr hp
    have h3 := P.facet a
    omega
  intro x hx
  exact mem_iUnion.mpr ⟨⟨i,heq⟩,hx⟩

theorem full_nonempty : Nonempty (Full P S a) := by
  by_cases hn : (P.face a).Nonempty
  · obtain ⟨j,hj⟩ := hn
    have hx : P.realization.mesh.vertices (P.cell a) j ∈ parentFace P a :=
      subset_convexHull ℝ _ (mem_image_of_mem _ hj)
    obtain ⟨i,_⟩ := mem_iUnion.mp (full_cover P S a hx)
    exact ⟨i⟩
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hd := P.facet a
    rw [he,Finset.card_empty] at hd
    obtain ⟨i,hi,_⟩ := child_at_reference S (P.cell a)
      (CompatibleNodal.reference_vertex_mem P.realization.mesh (P.cell a) 0)
    refine ⟨⟨⟨(i,∅),hi,?_⟩,hd⟩⟩
    change S.mesh.referenceFace i ∅ ⊆ _
    simp [MappedMesh.referenceFace]

theorem physical_cover :
    (⋃ i : Full P S a, S.mesh.physicalFace i.val.val.1 i.val.val.2) =
      P.realization.mesh.physicalFace (P.cell a) (P.face a) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hxi⟩ := mem_iUnion.mp hx
    obtain ⟨ξ,hξ,rfl⟩ := hxi
    refine ⟨ξ,i.val.property.2 hξ,?_⟩
    rw [S.forward_eq,i.val.property.1]
  · rintro ⟨ξ,hξ,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (full_cover P S a hξ)
    refine mem_iUnion.mpr ⟨i,ξ,hi,?_⟩
    rw [S.forward_eq,i.val.property.1]

end VolumeTrace

open VolumeTrace in
/-- Whole closed facets with literal identity reference maps. -/
theorem volume_trace_refinement (P : BoundaryPresentation Ω q)
    (S : RawSubdivision P.realization.toRegularRealization.toFixedRealization) :
    Nonempty (BoundaryTraceRefinement P S.realization) := by
  let e := fun a => (Fintype.equivFin (Full P S a)).symm
  refine ⟨{
    count := fun a => Fintype.card (Full P S a)
    positive := fun a => Fintype.card_pos_iff.mpr (full_nonempty P S a)
    cell := fun a b => (e a b).val.val.1
    face := fun a b => (e a b).val.val.2
    facet := fun a b => (e a b).property
    affine := fun _ _ => AffineMap.id ℝ (E d)
    referenceInside := ?_
    wholeTrace := ?_
    boundaryCover := ?_ }⟩
  · intro a b
    rintro _ ⟨ξ,hξ,rfl⟩
    exact (e a b).val.property.2 hξ
  · intro a b ξ hξ
    change (S.mesh.T (e a b).val.val.1).forward ξ = (P.extension a).map ξ
    rw [S.forward_eq,(e a b).val.property.1]
    exact ((P.extension a).agrees ((e a b).val.property.2 hξ)).symm
  · intro a
    rw [← physical_cover P S a]
    ext x
    constructor
    · intro hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e a b,hb⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨(e a).symm i,?_⟩
      simpa only [Equiv.apply_symm_apply] using! hi

end RitzPk.Completion.Public
