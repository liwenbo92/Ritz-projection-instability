import RitzPk.ResolutionFilling
import RitzPk.Completion.Public.AvailableHostReplacementFacts
import RitzPk.Completion.Public.AvailableScaleSeed

/-!
# Physical boundary parent control for an arbitrary nonlinear host

A closed inserted cell meeting the actual computational frontier
cannot come from the strictly interior core. Translate that statement
through both reference coordinates, preserving the old parent index.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal

variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

def Controlled (R : FixedRealization D) (i : Fin R.mesh.n) (L : ℝ) : Prop :=
  ∀ x ∈ (R.mesh.T i).refCell, ∀ y ∈ (R.mesh.T i).refCell,
    (diam (R.mesh.T i).cell/L)*dist x y ≤
      dist ((R.mesh.T i).forward x) ((R.mesh.T i).forward y) ∧
    dist ((R.mesh.T i).forward x) ((R.mesh.T i).forward y) ≤
      L*diam (R.mesh.T i).cell*dist x y

def Separated (F : BoundaryFittedMesh Q) (a : ℝ) : Prop :=
  ∀ t : simplicialTopCells F.complex,
    ¬simplicialTopCellHull F.complex t ⊆ (Q : Set (E d)) →
    a ≤ diam (simplicialTopCellHull F.complex t)

theorem return_separated [NeZero d] (R : FixedRealization D) (i : Fin R.mesh.n)
    (H : NormalizedHost d) (hQ : (H.refDomain : Set (E d)) = interior H.chart.refCell)
    (e : E d ≃ᵃ[ℝ] E d) (href : e '' H.chart.refCell = (R.mesh.T i).refCell)
    (F : BoundaryFittedMesh H.refDomain) {a C : ℝ} (hC : 0 < C)
    (he : LipschitzWith ⟨C,hC.le⟩ e) (hi : LipschitzWith ⟨C,hC.le⟩ e.symm)
    (ha : Separated F a) :
    Separated (returnedReferenceMesh R i H hQ e href F) (a/C) := by
  intro t hnot
  change simplicialTopCells (Host.referenceAffineMesh e F).complex at t
  obtain ⟨s,rfl⟩ := (Host.referenceAffineTopCell_bijective e F).2 t
  change ¬simplicialTopCellHull (Host.referenceAffineMesh e F).complex
    (Host.referenceAffineTopCell e F s) ⊆ (FixedHost.referenceOpen R.mesh i : Set (E d)) at hnot
  change a/C ≤ diam (simplicialTopCellHull (Host.referenceAffineMesh e F).complex
    (Host.referenceAffineTopCell e F s))
  rw [Host.referenceAffineTopCell_hull] at hnot ⊢
  have hnot' : ¬simplicialTopCellHull F.complex s ⊆ (H.refDomain : Set (E d)) := by
    intro h
    apply hnot
    rw [← returnedReference_domain R i H hQ e href]
    exact image_mono h
  have hne : (simplicialTopCellHull F.complex s).Nonempty := by
    obtain ⟨x,hx⟩ := F.complex.nonempty_of_mem_faces s.property.1
    exact ⟨x,subset_convexHull ℝ _ hx⟩
  exact (div_le_div_of_nonneg_right (ha s hnot') hC.le).trans
    (Host.lowShell_homeomorph_metric_bounds e.toContinuousAffineEquiv.toHomeomorph hC he hi
      hne (simplicialTopCellHull_isCompact F.complex s).isBounded).1

theorem boundary (hd : 2 ≤ d) (R : FixedRealization D) (i : Fin R.mesh.n)
    (F : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh i))
    (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh i) ≤ F.complex)
    {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (hmetric : Controlled R i L)
    (hsep : Separated F a) :
    BoundaryParentControl (FixedHost.oneHostReplacement R i F hd hboundary) (min 1 (a/L)) where
  positive := lt_min one_pos (div_pos ha hL)
  atMostOne := min_le_left _ _
  parentBoundary := (FixedHost.oneHostReplacement R i F hd hboundary).parent_boundary
  diameter := by
    intro j hj
    change min 1 (a/L) * diam (R.mesh.T (FixedHost.parent R i F j)).cell ≤
      diam ((FixedHost.mesh R i F).T j).cell
    change (((FixedHost.mesh R i F).T j).cell ∩ frontier (D : Set (E d))).Nonempty at hj
    rcases FixedHost.index_cases R i F j with ⟨u,hu,rfl⟩ | ⟨s,rfl⟩
    · rw [FixedHost.parent_exterior,FixedHost.exterior_cell]
      exact mul_le_of_le_one_left diam_nonneg (min_le_left _ _)
    rw [FixedHost.parent_inserted,FixedHost.inserted_cell]
    rw [FixedHost.inserted_cell] at hj
    obtain ⟨x,⟨ξ,hξ,rfl⟩,hx⟩ := hj
    have hs := hsep s (fun h => FixedChart.referenceInterior_misses_frontier
      R.mesh R.faceToFace R.boundaryFitted i (h hξ) hx)
    have hi := FixedChart.cell_diameter_pos (by omega : 0 < d) R.mesh i
    have hdiam := NormalizedReference.image_diameter_bounds_of_two_constants (R.mesh.T i)
      (div_pos hi hL) (mul_pos hL hi) hmetric
      (FixedHost.referenceCarrier_subset R i F s) (simplicialTopCellHull_isCompact _ _)
    calc
      _ ≤ (a/L)*diam (R.mesh.T i).cell :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hi.le
      _ = (diam (R.mesh.T i).cell/L) * a := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hs (div_pos hi hL).le).trans hdiam.1

end RitzPk.Resolution
