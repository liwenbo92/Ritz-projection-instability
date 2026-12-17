import RitzPk.Completion.Public.TwinRows
import RitzPk.Completion.Public.FixedRealizations

/-! Use the unchanged reference charts on the original domain. The
calibration only needs the support inclusion in that domain. The ledger,
retained mesh cells, centers and physical stage numbers are unchanged. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentReference
open RitzPk.Completion.Geometry.PersistentFixed RitzPk.Completion.Geometry.PersistentFrozen
open Inputs SeedGrid NodalImage Set Filter MeasureTheory Metric
open scoped Classical Topology

variable {n k p q s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {P : BoundaryPresentation Ω p} {T : ReconstructedBoundaryReference P}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g} {κ : ℝ}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}

structure ExactRow (I : Grid.InitialReservoir R) (k : ℕ) (hd : 2 ≤ n+1)
    (C : StructuralConstants (n+1) Ω) (ell Λ ν : ℝ) (r : ℕ) where
  family : StrongFamily Ω k hd .nonnegative C ell Λ ν
  fixed : FixedFamilyExtras R k hd C ell Λ ν family
  chart : Chart I
  level : ℕ → ℕ
  high : ∀ j, n+1+5 ≤ level j
  address_eq : ∃ t : ℕ, ∀ j,
    level j = siblingLevel (retainedRow (fun _ => 0) r t) j
  V : ℕ → TopologicalSpace.Opens (E (n+1))
  contained : ∀ j, (V j : Set (E (n+1))) ⊆ hostAt chart (level j)
  probe : ∀ j, Probe family j (V j)

def exactCalibration (A : Calibration H B) (hin : A.support ⊆ (Ω : Set (E (n+1)))) :
    Calibration H Ω where
  support := A.support
  compact := A.compact
  inside := hin
  η := A.η
  η_pos := A.η_pos
  shape := A.shape
  shape_pos := A.shape_pos
  creation_le := A.creation_le

def exactPatch {j m : ℕ} {M : MappedMesh Ω}
    (hin : A.support ⊆ (Ω : Set (E (n+1))))
    (L : RetainedPatch A j m M M (Equiv.refl _)) :
    RetainedPatch (exactCalibration A hin) j m M M (Equiv.refl _) where
  center := L.center
  body := L.body
  embed := L.embed
  sourceCell := L.sourceCell
  targetCell := L.targetCell
  affine := L.affine

theorem exact_shape (S : RawSubdivision R) (hκ : 0 < κ) (hs : RefShape S.mesh κ) :
    S.mesh.ShapeBound (2 * (2 * FixedChart.commonChartBound R)^2 * κ) := by
  intro t
  have hne : ((S.mesh.T t).refCell).Nonempty := by
    rw [← FixedChart.referenceBasis_hull S.mesh t]
    exact (affineBasisHull_interior_nonempty (FixedChart.referenceBasis S.mesh t)).mono interior_subset
  have h := FixedChart.image_shape_bound (by omega : 0 < n+1) R (S.parent t)
    (S.referenceInto t) (Host.chart_ref_compact (S.mesh.T t)) hne (hs t).1 (hs t).2
  rw [S.original_image t] at h
  have hl := FixedChart.commonChartBound_pos R
  have hp : R.chartBound (S.parent t) ≤ 2 * FixedChart.commonChartBound R :=
    (FixedChart.chartBound_le_common R (S.parent t)).trans (by linarith only [hl])
  have hsquare := pow_le_pow_left₀ (R.chartBiLipschitz (S.parent t)).1.le hp 2
  exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsquare (by norm_num : (0 : ℝ) ≤ 2)) hκ.le)⟩

private theorem meets_frontier (M : MappedMesh Ω) :
    ∃ t : Fin M.n, ((M.T t).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty := by
  let i : Fin M.n := ⟨0,M.nPos⟩
  obtain ⟨z,hz⟩ := bounded_open_frontier_nonempty (by omega : 0 < n+1) Ω M.bounded
    ((M.interiorsNonempty i).mono (M.interiorsFit i))
  have h := frontier_subset_closure hz
  rw [M.cover] at h
  obtain ⟨t,ht⟩ := mem_iUnion.mp h
  exact ⟨t,z,ht,hz⟩

private theorem identity_bounds {a x b u : ℝ} (ha : 0 < a) (hu : 0 < u)
    (h : 2 * a * u ≤ x ∧ 2 * x ≤ b * u) : a * u ≤ x ∧ x ≤ b * u := by
  constructor <;> linarith only [h.1,h.2,mul_pos ha hu]

set_option maxHeartbeats 1200000 in
def exactRun (hin : A.support ⊆ (Ω : Set (E (n+1)))) (hκ : 0 < κ)
    (X : ReferenceRun T.realization A W.m W.r)
    (sz : Sizes (T := T) (W := W) X κ) :
    GeometricRun Ω (exactCalibration A hin) W where
  domain := fun _ => Ω
  mesh := fun j => (X.raw j).mesh
  inner := fun _ => le_rfl
  supportInside := fun _ => hin
  shape := by
    intro j
    change (X.raw j).mesh.ShapeBound A.shape
    rw [sz.distortion]
    exact exact_shape (X.raw j) hκ (sz.shape j)
  faces := fun j => (X.raw j).faceToFace
  reference := fun j => (X.raw j).mesh
  transitions := X.transitions
  ledger := X.ledger
  physicalCell := fun _ => Equiv.refl _
  physicalCellLower := by
    intro j t
    rw [sz.lift]
    change 1/2 * diam ((X.raw j).mesh.T t).cell ≤ diam ((X.raw j).mesh.T t).cell
    exact mul_le_of_le_one_left diam_nonneg (by norm_num)
  boundaryWitness := fun j => meets_frontier (X.raw j).mesh
  boundary := fun j t ht =>
    identity_bounds H.boundaryLower_pos (dyadic_pos _) (sz.boundary j t ht)
  maximum := fun j => identity_bounds H.coarseLower_pos (dyadic_pos _) (sz.maximum j)
  patch := fun j => exactPatch hin (X.patch j)
  inserted := X.inserted
  wrapper := X.wrapper

end RitzPk.Completion.Public.PolynomialHistory.Twin
