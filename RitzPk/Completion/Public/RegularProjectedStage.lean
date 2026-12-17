import RitzPk.Completion.Public.RegularProjectionRate
import RitzPk.Completion.Public.RegularClosedImage
import RitzPk.Completion.Public.PolynomialReconstruction
import RitzPk.Completion.Public.RegularLocalGeometry

/-!
# Actual exact-domain stages and arbitrary small preparation

The input order is required only on the original boundary faces.  For
the preparation one fine dyadic subdivision suffices.  No instability
theorem and no graph description of the boundary enter this argument.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry PersistentFixed CompatibleNodal PolynomialHistory
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
namespace PolynomialHistory.ClosedFaces.ProjectionAt
variable {P : ClosedFaces Ω q} {S : RawSubdivision P.realization} {L : ℝ}
  (X : ProjectionAt P S L) (hd : 2 ≤ d)

def image : RegularImage q S.realization where
  home := X.motion.home hd
  lip := X.motion.lipschitz hd
  invLip := X.motion.inverse_lipschitz hd
  onto := X.motion.image hd
  fixed := by
    intro y hy
    rw [frontier,Ω.isOpen.interior_eq] at hy
    exact X.motion.fixed hd hy.2
  g := X.g
  regular := fun i => (X.regular i).1
  chart := fun i x hx => (X.chart i x hx).trans (X.motion.home_apply hd _).symm

def stage (hq : 1 ≤ q) : RegularRealization Ω q where
  toFixedRealization := (X.image hd).rawRealization
  regularCell i := Classical.choice ((X.image hd).finite_regular hq i)

def start : ChartRestrictions P.realization.mesh (X.image hd).raw (X.motion.home hd) where
  parent := S.parent
  reference := fun _ => AffineMap.id ℝ (E d)
  referenceInto := fun i _ hx => S.referenceInto i hx
  forwardIdentity := by
    intro i y hy
    change X.g i y = X.motion.home hd ((P.realization.mesh.T (S.parent i)).forward y)
    rw [← S.forward_eq i]
    exact (X.image hd).chart i hy

def step {T : RawSubdivision P.realization} {L' : ℝ} (Y : ProjectionAt P T L')
    (D : ChartRestrictions S.mesh T.mesh id) :
    ChartRestrictions (X.image hd).raw (Y.image hd).raw (X.motion.between Y.motion hd) where
  parent := D.parent
  reference := D.reference
  referenceInto := D.referenceInto
  forwardIdentity := by
    intro i x hx
    change Y.g i x = Y.motion.home hd
      ((X.motion.home hd).symm (X.g (D.parent i) (D.reference i x)))
    have he : (T.mesh.T i).forward x = (S.mesh.T (D.parent i)).forward (D.reference i x) :=
      D.forwardIdentity i hx
    have hy : Y.g i x = Y.motion.home hd ((T.mesh.T i).forward x) := (Y.image hd).chart i hx
    have hz : X.g (D.parent i) (D.reference i x) = X.motion.home hd
        ((S.mesh.T (D.parent i)).forward (D.reference i x)) :=
      (X.image hd).chart _ (D.referenceInto i hx)
    rw [hy,he,hz,Homeomorph.symm_apply_apply]

theorem retained (i : Fin S.mesh.n) (hi : S.mesh.WholeMapAffine i) :
    EqOn (X.motion.home hd) id (S.mesh.T i).cell := by
  intro x hx
  change X.motion.home hd x = x
  rw [X.motion.home_apply hd,X.unchanged i hi x hx,add_zero]

theorem incidence (i : Fin S.mesh.n)
    (hi : ¬ (X.image hd).raw.WholeMapAffine i) :
    ∃ a, physicalVertex (X.image hd).raw i a ∈ frontier (Ω : Set (E d)) ∧
      physicalVertex S.mesh i a ∈ frontier (Ω : Set (E d)) := by
  have hn : ¬ Disjoint (S.mesh.T i).cell (frontier (Ω : Set (E d))) :=
    fun h => hi ⟨_,X.interior i h⟩
  obtain ⟨x,hx,hf⟩ := Set.not_disjoint_iff.mp hn
  rw [← P.cover] at hf
  obtain ⟨b,hb⟩ := mem_iUnion.mp hf
  have hc : (S.mesh.T i).inverse x ∈ P.contact S b i := by
    refine ⟨(S.mesh.T i).mapsInverse hx,?_⟩
    rwa [(S.mesh.T i).rightInverse hx]
  rw [P.wall_contact S b i] at hc
  have hm : (BoundaryProjection.marked S.mesh (P.wall b) i).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [MappedMesh.referenceFace,h] at hc
  obtain ⟨a,ha⟩ := hm
  have hf' := P.wall_subset b ((BoundaryProjection.mem_marked S.mesh (P.wall b) i a).mp ha)
  refine ⟨a,?_,hf'⟩
  change X.g i (S.mesh.vertices i a) ∈ _
  have he : X.g i (S.mesh.vertices i a) = physicalVertex S.mesh i a +
      X.motion.displacement (physicalVertex S.mesh i a) :=
    X.chart i _ (reference_vertex_mem S.mesh i a)
  rwa [he,X.vertex i a,add_zero]

def transported : TransportedMeshRefinement P.realization.mesh (X.image hd).raw (X.motion.home hd) :=
  ChartRestrictions.complete _ (X.motion.image hd) P.realization.faceToFace (X.start hd)

def freeze (hq : 1 ≤ q) (K : AffineRealizationReservoir (X.image hd).rawRealization) :
    FrozenStage P.realization q where
  base := X.stage hd hq
  core := K
  step := RegularTransfer.ofSubdivision _ (X.motion.image hd) (X.motion.lipschitz hd)
    (X.motion.inverse_lipschitz hd) (X.transported hd) 1
  subdivision := X.transported hd
  L := 2
  lip := X.motion.lipschitz hd
  invLip := X.motion.inverse_lipschitz hd
  image := X.motion.image hd
  boundary := (X.image hd).fixed
  outside := fun _ hx => X.motion.fixed hd hx

end PolynomialHistory.ClosedFaces.ProjectionAt

set_option maxHeartbeats 2200000 in
theorem small_frozen_stage (hd : 2 ≤ d) (hq : 1 ≤ q)
    (P : ClosedFaces Ω q) (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (hne : (Ω : Set (E d)).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : FrozenStage P.realization q,
      (∀ x ∈ (Ω : Set (E d)), dist (B.step.forward x) x < ε) ∧
      ∀ x ∈ (Ω : Set (E d)), ∀ y ∈ (Ω : Set (E d)),
        dist (B.step.forward x-x) (B.step.forward y-y) ≤ ε*dist x y := by
  let R := P.realization
  have hd' : 0 < d := by omega
  obtain ⟨_,κ,_,hk,hshape⟩ := FixedGrid.raw_reference_bounds hd' R
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hx)
  have ht := FixedGrid.rawDyadic_maxDiameter_tendsto hd' R
  have hv := (P.rate_limit reg κ).comp ht
  obtain ⟨m,hm,hl⟩ := ((ht.eventually (Iio_mem_nhds (lt_min hr zero_lt_one))).and
    (hv.eventually (Iio_mem_nhds (lt_min (by norm_num : (0:ℝ) < 1/2) hε)))).exists
  let S := FaceJet.preparation R m
  let h := S.mesh.maxDiameter
  have hh : 0 < h := (FixedChart.diameters_pos hd' S.mesh).2
  have hsize : h < min r 1 := hm
  have hrate : P.rate κ h < min (1/2) ε := hl
  have hsh : NodalImage.RefShape S.mesh κ :=
    fun i => (hshape (2^m) (pow_pos (by decide : (0:ℕ) < 2) m) i).2
  obtain ⟨Z⟩ := P.project_at S reg hk hsh hh le_rfl (hrate.le.trans (min_le_left _ _))
  obtain ⟨j,hj⟩ := FaceJet.interior_host S.mesh hx hball (hsize.trans_le (min_le_left _ _))
  have host : (Z.image hd).raw.WholeMapAffine j := ⟨Prism.referenceSecant S.mesh j,Z.interior j hj⟩
  obtain ⟨K⟩ := reservoir_of_whole_cell (Z.image hd).rawRealization j host
  have he := hrate.trans_le (min_le_right _ _)
  refine ⟨Z.freeze hd hq K,?_,?_⟩
  · intro y _
    change dist (Z.motion.home hd y) y < ε
    rw [Z.motion.home_apply hd,dist_eq_norm,add_sub_cancel_left]
    exact (Z.value hh.le le_rfl y).trans_lt
      ((mul_le_of_le_one_right Z.nonnegative (hsize.le.trans (min_le_right _ _))).trans_lt he)
  · intro u _ v _
    change dist (Z.motion.home hd u-u) (Z.motion.home hd v-v) ≤ _
    rw [Z.motion.home_apply hd,Z.motion.home_apply hd,add_sub_cancel_left,add_sub_cancel_left]
    exact (Z.lip u v).trans (mul_le_mul_of_nonneg_right he.le dist_nonneg)

/-- All degrees are transported by a single arbitrarily small preparation.
The constants of later reconstructions are still free parameters. -/
theorem G08_preparation (hd : 2 ≤ d) (hq : 1 ≤ q)
    (V : BoundaryRegularRealization Ω q) (hne : (Ω : Set (E d)).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : FrozenStage V.toRegularRealization.toFixedRealization q,
      (∀ x ∈ (Ω : Set (E d)), dist (B.step.forward x) x < ε) ∧
      ∀ x ∈ (Ω : Set (E d)), ∀ y ∈ (Ω : Set (E d)),
        dist (B.step.forward x-x) (B.step.forward y-y) ≤ ε*dist x y :=
  small_frozen_stage hd hq (ClosedFaces.supplied V) V.regularCell hne hε

end RitzPk.Completion.Public
