import RitzPk.Completion.Public.PolynomialImageBounds

/-! Actual normalized polynomial charts and regular inverse representatives.
The new inverse may differ outside its cell. The complete finite element
space, its boundary nodes and every retained affine chart are preserved. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry Set Metric MeasureTheory
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {U : FixedRealization Ω} {L : ℝ}

theorem nonsingular_of_metric (hd : 0 < d) (M : MappedMesh Ω) (hm : M.MetricBounds L)
    (i : Fin M.n) (hf : ContDiff ℝ ⊤ (M.T i).forward) :
    ∀ x ∈ (M.T i).refCell, ∃ A : E d ≃L[ℝ] E d,
      fderiv ℝ (M.T i).forward x = A.toContinuousLinearMap := by
  have hc : (M.T i).refCell ⊆ closure (interior (M.T i).refCell) := by
    rw [← FixedChart.referenceBasis_hull]
    exact affineBasisHull_subset_closure_interior (FixedChart.referenceBasis M i)
  have hp := div_pos (FixedChart.cell_diameter_pos hd M i) hm.1
  intro x hx
  refine CellwiseLift.nonsingular_on_closed_cell (L := (diam (M.T i).cell / L)⁻¹)
    hc isOpen_univ (subset_univ _) ((hf.of_le le_top).contDiffOn) ?_ hx
  intro a ha b hb
  rw [← div_eq_inv_mul, le_div_iff₀ hp, mul_comm]
  exact (hm.2 i a ha b hb).1

variable {K : ℝ≥0}

structure Stage (U : FixedRealization Ω) (q : ℕ) (K : ℝ≥0 := 2) extends Motion U q K where
  nonsingular : ∀ i x, x ∈ ((normal toMotion.raw).T i).refCell →
    ∃ A : E d ≃L[ℝ] E d, fderiv ℝ ((normal toMotion.raw).T i).forward x = A.toContinuousLinearMap
  patch : ∀ i, InversePatch.Reversible ((normal toMotion.raw).T i) ↑(q+1 : ℕ)

def Motion.stage (X : Motion U q K) (hd : 0 < d) (hm : (normal X.raw).MetricBounds L) :
    Stage U q K where
  toMotion := X
  nonsingular i := nonsingular_of_metric hd _ hm i (X.smooth i)
  patch i := Classical.choice (InversePatch.exists_reversible ((normal X.raw).T i)
    (by exact_mod_cast (Nat.succ_pos q) : (1 : WithTop ℕ∞) ≤ ↑(q+1 : ℕ)) ((X.smooth i).of_le le_top)
    (nonsingular_of_metric hd _ hm i (X.smooth i)))

namespace Stage
variable (Y : Stage U q K)

def mesh : MappedMesh Y.domain := InversePatch.mesh (normal Y.raw) (fun i => (Y.patch i).toData)

theorem space (p : Fin U.mesh.n → ℕ) :
    fullMappedP Y.domain p Y.mesh.T = fullMappedP Y.domain p (normal Y.raw).T :=
  InversePatch.range_eq (normal Y.raw) (fun i => (Y.patch i).toData) p

def lift : ChartLift U.mesh Y.mesh (Equiv.refl _) K where
  home := Y.home
  image := rfl
  lip := Y.lip
  invLip := Y.invLip
  image_cell _ := rfl
  changeRef i := (toRaw Y.raw i).symm
  coordinate := by
    intro i x hx
    change (toRaw Y.raw i).symm ((U.mesh.T i).inverse x) = (Y.patch i).g (Y.home x)
    rw [(Y.patch i).eqOn (show Y.home x ∈ ((normal Y.raw).T i).cell from ⟨x,hx,rfl⟩)]
    change _ = (toRaw Y.raw i).symm ((U.mesh.T i).inverse (Y.home.symm (Y.home x)))
    rw [Y.home.symm_apply_apply]

theorem conforms [NeZero K] :
    Y.mesh.FaceToFace ∧ Y.mesh.CompatibleMaps ∧ Y.mesh.BoundaryFitted :=
  conformity Y.rawRealization

theorem polynomial : Y.mesh.PolynomialGeometryOn q :=
  fun i t => ⟨_,Y.degree i t,fun _ _ => rfl⟩

def regular (i : Fin U.mesh.n) : RegularCellExtension (Y.mesh.T i) q where
  neighborhood := univ
  neighborhood_open := isOpen_univ
  contains := subset_univ _
  regular := ((Y.smooth i).of_le le_top).contDiffOn
  nonsingular := Y.nonsingular i

theorem inverse (i : Fin U.mesh.n) :
    ∃ V : Set (E d), IsOpen V ∧ (Y.mesh.T i).cell ⊆ V ∧
      ContDiffOn ℝ (q+1) (Y.mesh.T i).inverse V :=
  ⟨(Y.patch i).V,(Y.patch i).op,(Y.patch i).contains,by simpa using! (Y.patch i).regular⟩

/-- The integer-mass formula in the public statement uses a single
factor q⁻¹ outside the finite sum. -/
theorem boundary_nodes (i : Fin U.mesh.n) (s : Finset (Fin (d+1)))
    (hs : Y.mesh.physicalFace i s ⊆ frontier (Y.domain : Set (E d)))
    (a : Fin (d+1) → ℕ) (ha : (∑ t, a t) = q) (hz : ∀ t, t ∉ s → a t = 0) :
    (Y.mesh.T i).forward ((q : ℝ)⁻¹ • ∑ t, (a t : ℝ) • Y.mesh.vertices i t) ∈
      frontier (Ω : Set (E d)) := by
  have hb (t : Fin (d+1)) : a t ≤ q := by
    rw [← ha]
    exact Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  let b : BaryIndex d q := ⟨fun t => ⟨a t,Nat.lt_succ_of_le (hb t)⟩,ha⟩
  let c := FixedGrid.canonicalBasis d
  let u := CompatibleNodal.referenceBasis U.mesh i
  have he : (q : ℝ)⁻¹ • ∑ t, (a t : ℝ) • Y.mesh.vertices i t = latticeNode c b := by
    rw [Finset.smul_sum, latticeNode]
    apply Finset.sum_congr rfl
    intro t _
    rw [smul_smul]
    change ((q:ℝ)⁻¹*(a t : ℝ)) • c t = ((a t : ℝ)/(q:ℝ)) • c t
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  change poly U.mesh q i (AffineSimplexNormalization.basisEquiv c u (latticeNode c b)) ∈ _
  rw [CoordinateNecessity.basisEquiv_latticeNode c u Y.positive b, poly_node U.mesh Y.positive i b]
  have hface : PolynomialNodal.physicalNode U.mesh i b ∈ U.mesh.physicalFace i s :=
    ⟨latticeNode u b, FullMappedNodal.latticeNode_mem_face u Y.positive s b hz,rfl⟩
  change (normal Y.raw).physicalFace i s ⊆ _ at hs
  rw [normal_face,Y.toMotion.raw_face,← Y.toMotion.frontier_eq] at hs
  obtain ⟨z,hz',heq⟩ := hs (mem_image_of_mem Y.home hface)
  exact Y.home.injective heq ▸ hz'

theorem boundary_witness (hd : 0 < d) :
    ∃ i : Fin Y.mesh.n, ((Y.mesh.T i).cell ∩ frontier (Y.domain : Set (E d))).Nonempty := by
  let i : Fin Y.mesh.n := ⟨0,Y.mesh.nPos⟩
  obtain ⟨z,hz⟩ := bounded_open_frontier_nonempty hd Y.domain Y.mesh.bounded
    ((Y.mesh.interiorsNonempty i).mono (Y.mesh.interiorsFit i))
  have h := frontier_subset_closure hz
  rw [Y.mesh.cover] at h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact ⟨j,z,hj,hz⟩

theorem maximum :
    U.mesh.maxDiameter ≤ (K:ℝ) * Y.mesh.maxDiameter ∧
    Y.mesh.maxDiameter ≤ (K:ℝ) * U.mesh.maxDiameter := by
  constructor
  · apply csSup_le U.mesh.diameterValues_nonempty
    rintro _ ⟨i,rfl⟩
    exact (Y.diam_bounds i).1.trans (mul_le_mul_of_nonneg_left
      (CompatibleNodal.cell_diameter_le_maximum Y.mesh i) K.coe_nonneg)
  · apply csSup_le Y.mesh.diameterValues_nonempty
    rintro _ ⟨i,rfl⟩
    exact (Y.diam_bounds i).2.trans (mul_le_mul_of_nonneg_left
      (CompatibleNodal.cell_diameter_le_maximum U.mesh i) K.coe_nonneg)

end Stage
end RitzPk.Completion.Public.PolynomialHistory.NodalImage
