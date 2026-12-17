import RitzPk.Completion.Public.RegularTransportAlgebra
import RitzPk.Completion.Public.AvailableHostGeometry

/-! Exact reference partitions via the actual children of each parent. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.TransportedMeshRefinement
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric MeasureTheory
open RitzPk.Completion.Geometry.Host
open scoped Topology NNReal ENNReal Classical
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {M N : MappedMesh Ω}
  {f : E d → E d}

theorem reference_equiv (S : TransportedMeshRefinement M N f) (i : Fin N.n) :
    ∃ A : E d ≃ᵃ[ℝ] E d, A.toAffineMap = S.reference i := by
  let a := S.reference i
  have hi : Function.Injective a := by
    apply AvailableHost.affine_injective_of_injOn (U := (N.T i).refCell)
    · rw [← AvailableHost.referenceBasis_hull N i]
      exact affineBasisHull_interior_nonempty _
    · intro x hx y hy h
      apply chart_forward_injOn (N.T i) hx hy
      rw [S.forwardIdentity i hx,S.forwardIdentity i hy]
      exact congrArg (f ∘ (M.T (S.parent i)).forward) h
  have hs : Function.Surjective a.linear :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp
      (a.linear_injective_iff.mpr hi)
  have ha : Function.Surjective a := by
    intro y
    obtain ⟨x,hx⟩ := hs (y-a 0)
    exact ⟨x,by simpa only [vadd_eq_add,add_zero,hx,sub_add_cancel] using
      a.map_vadd (0 : E d) x⟩
  exact ⟨AffineEquiv.ofBijective (φ := a) ⟨hi,ha⟩,rfl⟩

theorem reference_piece (S : TransportedMeshRefinement M N f)
    (i : Fin N.n) {j : Fin M.n} (hi : S.parent i = j)
    {x : E d} (hx : x ∈ (N.T i).refCell) :
    S.reference i x ∈ (M.T j).refCell ∧
    (N.T i).forward x = f ((M.T j).forward (S.reference i x)) := by
  subst j
  exact ⟨S.referenceInto i hx,S.forwardIdentity i hx⟩

theorem preimage_piece (S : TransportedMeshRefinement M N f)
    {g : E d → E d} (h : Function.LeftInverse g f) {j : Fin M.n} (i : Fin N.n)
    (hi : S.parent i = j) {x : E d}
    (hx : x ∈ S.reference i '' (N.T i).refCell) :
    x ∈ (M.T j).refCell ∧ f ((M.T j).forward x) ∈ (N.T i).cell ∧
    (M.T j).inverse (g (f ((M.T j).forward x))) = x := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨hz',he⟩ := S.reference_piece i hi hz
  refine ⟨hz',?_,?_⟩
  · rw [← he]
    exact (N.T i).mapsForward hz
  · exact (congrArg (M.T j).inverse (h _)).trans ((M.T j).leftInverse hz')

theorem reference_cover (S : TransportedMeshRefinement M N f)
    {g : E d → E d} (h : Function.LeftInverse g f) (j : Fin M.n) :
    (⋃ i : {i // S.parent i = j}, S.reference i.val '' (N.T i.val).refCell) =
      (M.T j).refCell := by
  apply Subset.antisymm
  · exact iUnion_subset (fun i _ hx => (S.preimage_piece h i.val i.property hx).1)
  · intro x hx
    have hx' : f ((M.T j).forward x) ∈ f '' (M.T j).cell :=
      mem_image_of_mem _ ((M.T j).mapsForward hx)
    rw [S.parentCover] at hx'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
    obtain ⟨hij,hxi⟩ := mem_iUnion.mp hi
    apply mem_iUnion.mpr
    refine ⟨⟨i,hij⟩,(N.T i).inverse (f ((M.T j).forward x)),(N.T i).mapsInverse hxi,?_⟩
    have hc := (S.inverse_coordinates h i hxi).2
    rw [h ((M.T j).forward x),hij,(M.T j).leftInverse hx] at hc
    exact hc.symm

theorem affine_regular (A : E d →ᵃ[ℝ] E d) (r : ℕ) :
    ContDiff ℝ r (A : E d → E d) := by
  have h : (A : E d → E d) = fun x => A.linear.toContinuousLinearMap x+A 0 := A.decomp
  rw [h]
  exact A.linear.toContinuousLinearMap.contDiff.add contDiff_const

theorem pieces {R : FixedRealization Ω} {m r : ℕ}
    (S : TransportedMeshRefinement R.mesh N f) {g : E d → E d}
    (h : Function.LeftInverse g f) {L : ℝ≥0} (hg : LipschitzWith L g)
    (reg : ∀ i, RegularCellExtension (N.T i) m) (hr : r ≤ m) (j : Fin R.mesh.n) :
    Nonempty (PiecewiseRegularOn (f ∘ (R.mesh.T j).forward) (R.mesh.T j).refCell r) := by
  classical
  let I := {i : Fin N.n // S.parent i = j}
  let n := Fintype.card I
  let e : Fin n ≃ I := (Fintype.equivFin I).symm
  let b (i : Fin n) := (e i).val
  have hb (i : Fin n) : S.parent (b i) = j := (e i).property
  choose A hA using S.reference_equiv
  let v (i : Fin n) := (A (b i)) ∘ N.vertices (b i)
  let W (i : Fin n) := (A (b i)).symm.toAffineMap
  have hW (i : Fin n) := affine_regular (W i) r
  have hi (i : Fin n) : convexHull ℝ (range (v i)) =
      S.reference (b i) '' (N.T (b i)).refCell := by
    rw [N.refSimplex,← hA,(A (b i)).toAffineMap.image_convexHull]
    exact congrArg (convexHull ℝ) (Set.range_comp _ _)
  have hw (i : Fin n) (x : E d) : W i (S.reference (b i) x) = x := by
    rw [← hA]
    exact (A (b i)).symm_apply_apply _
  have hcover : (⋃ i, convexHull ℝ (range (v i))) = (R.mesh.T j).refCell := by
    simp only [hi]
    rw [← S.reference_cover h j]
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi'⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨e i,hi'⟩
    · intro hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      obtain ⟨i,rfl⟩ := e.surjective a
      exact mem_iUnion.mpr ⟨i,ha⟩
  have hpos : 0 < n := by
    obtain ⟨x,hx⟩ := R.mesh.interiorsNonempty j
    have hx' := (R.mesh.T j).mapsInverse (interior_subset hx)
    rw [← S.reference_cover h j] at hx'
    obtain ⟨i,_⟩ := mem_iUnion.mp hx'
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  refine ⟨⟨n,hpos,v,fun i => (N.independent (b i)).map' (A (b i)).toAffineMap
    (A (b i)).injective,hcover,?_,fun i => (N.T (b i)).forward ∘ W i,
    fun i => W i ⁻¹' (reg (b i)).neighborhood,
    fun i => (reg (b i)).neighborhood_open.preimage (hW i).continuous,?_,?_,?_⟩⟩
  · intro i l hil
    rw [hi,hi]
    apply Set.disjoint_left.mpr
    intro x hxi hxl
    have hne : b i ≠ b l := fun he => hil (e.injective (Subtype.ext he))
    let T := R.mesh.T j
    let B := (N.T (b i)).cell ∩ (N.T (b l)).cell
    have hnull : volume (g '' B) = 0 :=
      lipschitzOn_image_null hg.lipschitzOnWith (N.aeDisjoint hne)
    have hm : volume (T.inverse '' (T.cell ∩ (g '' B))) = 0 :=
      closedCell_inverse_image_null T (R.chartBiLipschitz j) inter_subset_left
        (measure_mono_null inter_subset_right hnull)
    have hmeet : (interior (S.reference (b i) '' (N.T (b i)).refCell) ∩
        interior (S.reference (b l) '' (N.T (b l)).refCell)).Nonempty := ⟨x,hxi,hxl⟩
    apply ((isOpen_interior.inter isOpen_interior).measure_pos volume hmeet).ne'
    apply measure_mono_null _ hm
    intro y hy
    obtain ⟨hy',hyi,hinv⟩ := S.preimage_piece h (b i) (hb i) (interior_subset hy.1)
    have hyl := (S.preimage_piece h (b l) (hb l) (interior_subset hy.2)).2.1
    have hcell : g (f (T.forward y)) ∈ T.cell := by
      rw [h (T.forward y)]
      exact T.mapsForward hy'
    exact ⟨g (f (T.forward y)),⟨hcell,⟨f (T.forward y),⟨hyi,hyl⟩,rfl⟩⟩,hinv⟩
  · intro i
    rw [hi]
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_preimage,hw]
    exact (reg _).contains hx
  · intro i
    exact ((reg (b i)).regular.of_le (by exact_mod_cast hr : (r : WithTop ℕ∞) ≤ m)).comp
      (hW i).contDiffOn (fun _ hx => hx)
  · intro i
    rw [hi]
    rintro _ ⟨x,hx,rfl⟩
    rw [Function.comp_apply,hw]
    exact (S.reference_piece (b i) (hb i) hx).2

end RitzPk.Completion.Public.TransportedMeshRefinement
