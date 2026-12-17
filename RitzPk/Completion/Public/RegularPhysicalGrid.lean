import RitzPk.Completion.Public.RegularPhysicalInverse

/-!
# An exact physical history on any supplied affine core

Take the inserted reference run first. Boundary reconstruction on this
run is identical on every affine child. Thus the same placed catalogue,
including every interior tree cell and all collar cells, is available
for the independent physical Ritz pairing at each level.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed Set Metric MeasureTheory Filter
open PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage (RefShape)
open scoped Classical NNReal Topology

variable {n m k s g : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {P : ClosedFaces Ω m} {H : PersistentHistoryConstants (n+1) k}
  {A : Calibration H Ω} {W : Levels 1 (fun t => t^1) s g} {κ : ℝ}

namespace Active
def retain {j u : ℕ} {S : RawSubdivision P.realization} {L : ℝ}
    (patch : RetainedPatch A j u S.mesh S.mesh (Equiv.refl _))
    (Z : ProjectionAt P S L) (hd : 2 ≤ n+1) (hm : 1 ≤ m) :
    RetainedPatch A j u S.mesh (Z.output hd hm) (Equiv.refl _) where
  center := patch.center
  body := patch.body
  embed := patch.embed
  sourceCell := patch.sourceCell
  targetCell t := (Z.unchanged_cell hd (patch.embed t) (patch.affine t)).1.trans (patch.sourceCell t)
  affine t := (Z.unchanged_cell hd (patch.embed t) (patch.affine t)).2

theorem boundary_witness (hd : 0 < n+1) (M : MappedMesh Ω) :
    ∃ i : Fin M.n, ((M.T i).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty := by
  let i : Fin M.n := ⟨0,M.nPos⟩
  obtain ⟨z,hz⟩ := bounded_open_frontier_nonempty hd Ω M.bounded
    ((M.interiorsNonempty i).mono (M.interiorsFit i))
  have h := frontier_subset_closure hz
  rw [M.cover] at h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  exact ⟨j,z,hj,hz⟩

structure Sizes (X : SeedGrid.ReferenceRun P.realization A W.m W.r) (κ : ℝ) : Prop where
  lift : H.liftLower = 1/2
  distortion : A.shape = 2 * (2 * FixedChart.commonChartBound P.realization)^2 * κ
  shape : ∀ j, RefShape (X.raw j).mesh κ
  maximum : ∀ j,
    2 * H.coarseLower * dyadic (W.m j) ≤ (X.raw j).mesh.maxDiameter ∧
    2 * (X.raw j).mesh.maxDiameter ≤ H.coarseUpper * dyadic (W.m j)
  boundary : ∀ j i, (((X.raw j).mesh.T i).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty →
    2 * H.boundaryLower * dyadic (W.r j) ≤ diam ((X.raw j).mesh.T i).cell ∧
    2 * diam ((X.raw j).mesh.T i).cell ≤ H.boundaryUpper * dyadic (W.r j)

set_option maxHeartbeats 1800000 in
def runAt {t : ℝ} (hd : 2 ≤ n+1) (hm : 1 ≤ m) (hκ : 0 < κ)
    (X : SeedGrid.ReferenceRun P.realization A W.m W.r)
    (sz : Sizes (P := P) (W := W) X κ)
    (Z : ∀ j, ProjectionAt P (X.raw j) (P.rate t (X.raw j).mesh.maxDiameter)) :
    GeometricRun Ω A W := by
  let Y := fun j => (Z j).image hd
  exact {
    domain := fun _ => Ω
    mesh := fun j => (Z j).output hd hm
    inner := fun _ => le_rfl
    supportInside := fun _ => A.inside
    shape := by
      intro j
      rw [sz.distortion]
      exact (Y j).shape (by omega) hκ (sz.shape j)
        (FixedChart.commonChartBound_pos P.realization)
        (fun i => FixedChart.chartBound_le_common P.realization ((X.raw j).parent i))
    faces := fun j => (Y j).rawRealization.faceToFace
    reference := fun j => (X.raw j).mesh
    transitions := X.transitions
    ledger := X.ledger
    physicalCell := fun _ => Equiv.refl _
    physicalCellLower := by
      intro j i
      rw [sz.lift]
      change 1/2 * diam ((X.raw j).mesh.T i).cell ≤ diam ((Y j).raw.T i).cell
      linarith only [show diam ((X.raw j).mesh.T i).cell ≤ 2 * diam ((Y j).raw.T i).cell from
        ((Y j).diam_bounds i).1]
    boundaryWitness := fun j => boundary_witness (by omega) (Y j).raw
    boundary := by
      intro j i hi
      obtain ⟨h₁,h₂⟩ := sz.boundary j i (((Y j).boundary_iff i).mp hi)
      have hb : diam ((X.raw j).mesh.T i).cell ≤ 2 * diam ((Y j).raw.T i).cell ∧
          diam ((Y j).raw.T i).cell ≤ 2 * diam ((X.raw j).mesh.T i).cell :=
        (Y j).diam_bounds i
      refine ⟨?_,hb.2.trans h₂⟩
      change H.boundaryLower * dyadic (W.r j) ≤ diam ((Y j).raw.T i).cell
      linarith only [h₁,hb.1]
    maximum := by
      intro j
      have hb : (X.raw j).mesh.maxDiameter ≤ 2 * (Y j).raw.maxDiameter ∧
          (Y j).raw.maxDiameter ≤ 2 * (X.raw j).mesh.maxDiameter := (Y j).maximum
      refine ⟨?_,hb.2.trans (sz.maximum j).2⟩
      change H.coarseLower * dyadic (W.m j) ≤ (Y j).raw.maxDiameter
      linarith only [(sz.maximum j).1,hb.1]
    patch := fun j => retain (X.patch j) (Z j) hd hm
    inserted := X.inserted
    wrapper := X.wrapper }

set_option maxHeartbeats 1800000 in
def run (hd : 2 ≤ n+1) (hm : 1 ≤ m) (hκ : 0 < κ)
    (X : SeedGrid.ReferenceRun P.realization A W.m W.r)
    (sz : Sizes (P := P) (W := W) X κ)
    (Z : ∀ j, ProjectionAt P (X.raw j) (P.rate κ (X.raw j).mesh.maxDiameter)) :
    GeometricRun Ω A W :=
  runAt (P := P) (W := W) (t := κ) hd hm hκ X sz Z

theorem choose_initial (hd : 0 < n+1) (R : FixedRealization Ω) (K : AffineRealizationReservoir R) :
    ∃ I : PersistentReference.Grid.InitialReservoir R, I.support ⊆ K.reservoir ∧
      R.mesh.WholeMapAffine (I.subdivision.parent I.cell) := by
  obtain ⟨I,hI⟩ := RegularLocalization.initial_inside hd R K.interior_nonempty K.inside
  have hs : I.support ⊆ K.reservoir := hI.trans interior_subset
  refine ⟨I,hs,?_⟩
  obtain ⟨x,hx⟩ := I.subdivision.mesh.interiorsNonempty I.cell
  have hx' : x ∈ I.support := interior_subset hx
  have he : I.subdivision.parent I.cell = K.host := by
    by_contra hn
    exact Set.disjoint_left.mp (SuppliedNormalized.original_exterior_disjoint_interior
      R K.host _ hn) (I.subdivision.physical_subset I.cell hx') (K.hostInside (hs hx'))
  rw [he]
  exact K.affine

set_option maxHeartbeats 1800000 in
theorem calibrated (P : ClosedFaces Ω m) (core : AffineRealizationReservoir P.realization)
    (hd : 2 ≤ n+1) (hk : 1 ≤ k) (seed : EnclosedSeed (n+1) k) :
    ∃ (H : PersistentHistoryConstants (n+1) k) (A : Calibration H Ω) (κ lo up : ℝ),
      A.support ⊆ core.reservoir ∧ 0 < κ ∧ 0 < lo ∧ 0 < up ∧
      ∀ {s g : ℕ} (W : Levels 1 (fun t => t^1) s g), W.r = W.m → 1 ≤ g → 1 ≤ s →
        ∃ X : SeedGrid.ReferenceRun P.realization A W.m W.r,
          Sizes (P := P) (W := W) X κ ∧ ∀ j,
            lo*dyadic (W.m j) ≤ (X.raw j).mesh.maxDiameter ∧
            (X.raw j).mesh.maxDiameter ≤ up*dyadic (W.m j) := by
  obtain ⟨I,hI,ha⟩ := choose_initial (by omega) P.realization core
  obtain ⟨K⟩ := seed.canonicalInputs hk hd
  have hi : I.support ⊆ (Ω : Set (E (n+1))) := I.support_inside
  obtain ⟨D,κ,lo,up,hκ,hlo,hup,grid⟩ := SeedGrid.equal_clock_estimates I ha hi K
  let L := FixedChart.commonChartBound P.realization
  have hL : 0 < L := FixedChart.commonChartBound_pos P.realization
  let p : SeedGrid.Parameters := {
    liftLower := 1/2
    shape := 2*(2*L)^2*κ
    coarseLower := lo/2
    coarseUpper := 2*up
    boundaryLower := lo/2
    boundaryUpper := 2*up
    liftLower_pos := by norm_num
    shape_pos := by positivity
    coarseLower_pos := half_pos hlo
    coarseUpper_pos := by positivity
    boundaryLower_pos := half_pos hlo
    boundaryUpper_pos := by positivity
    minimumClockGap := 1
    minimumClockGap_pos := Nat.zero_lt_one }
  let A := D.calibration I hi p
  refine ⟨D.constants p,A,κ,lo,up,hI,hκ,hlo,hup,?_⟩
  intro s g W he hg' hs
  have hm : StrictMono W.m := strictMono_nat_of_lt_succ (fun i => by
    have h := W.step i
    omega)
  have hfirst : 1 ≤ W.m 0 := hs.trans W.ready
  obtain ⟨X₀,hX₀⟩ := grid p W.m hm hfirst
  have heq : ∃ X : SeedGrid.ReferenceRun P.realization A W.m W.r, ∀ j,
      RefShape (X.raw j).mesh κ ∧
      (lo*dyadic (W.m j) ≤ (X.raw j).mesh.maxDiameter ∧
        (X.raw j).mesh.maxDiameter ≤ up*dyadic (W.m j)) ∧
      ∀ i, (((X.raw j).mesh.T i).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty →
        lo*dyadic (W.m j) ≤ diam ((X.raw j).mesh.T i).cell := by
    rw [he]
    exact ⟨X₀,hX₀⟩
  obtain ⟨X,hX⟩ := heq
  have hsz : Sizes (P := P) (W := W) X κ := by
    refine ⟨rfl,rfl,fun j => (hX j).1,?_,?_⟩
    · intro j
      change 2*(lo/2)*dyadic (W.m j) ≤ _ ∧ _ ≤ 2*up*dyadic (W.m j)
      constructor
      · rw [show 2*(lo/2) = lo by ring]
        exact (hX j).2.1.1
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hX j).2.1.2 (by norm_num)
    · intro j i hi'
      change 2*(lo/2)*dyadic (W.r j) ≤ _ ∧ _ ≤ 2*up*dyadic (W.r j)
      have hdij := congrFun he j
      rw [hdij,show 2*(lo/2) = lo by ring]
      refine ⟨(hX j).2.2 i hi',?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((CompatibleNodal.cell_diameter_le_maximum (X.raw j).mesh i).trans (hX j).2.1.2) (by norm_num)
  exact ⟨X,hsz,fun j => (hX j).2.1⟩

end Active
end RitzPk.Completion.Public.RegularPhysical
