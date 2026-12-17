import RitzPk.Analysis.FullMappedPk
import RitzPk.Certificates.StageFinish
import RitzMain.Geometry.PhysicalInradius

/-! Actual finite mapped mesh semantics. Reference charts and physical
cells are explicit. A geometric face-to-face mesh and agreement of full
face maps are distinct predicates. No regular-open assumption is imposed
on the generic intrinsic space. Strong geometry producers must discharge
these and their additional exact/moving domain contracts. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter
open scoped Topology
variable {d : ℕ}

structure MappedMesh (D : TopologicalSpace.Opens (E d)) where
  n : ℕ
  nPos : 0 < n
  bounded : Bornology.IsBounded (D : Set (E d))
  T : Fin n → MappedCell d
  vertices : Fin n → Fin (d+1) → E d
  independent : ∀ i, AffineIndependent ℝ (vertices i)
  refSimplex : ∀ i, (T i).refCell = convexHull ℝ (range (vertices i))
  interiorsFit : ∀ i, interior (T i).cell ⊆ (D : Set (E d))
  interiorsNonempty : ∀ i, (interior (T i).cell).Nonempty
  cover : closure (D : Set (E d)) = ⋃ i, (T i).cell
  aeDisjoint : Pairwise (fun i j => AEDisjoint volume (T i).cell (T j).cell)

namespace MappedMesh
variable {D : TopologicalSpace.Opens (E d)} (M : MappedMesh D)

def referenceFace (i : Fin M.n) (s : Finset (Fin (d+1))) : Set (E d) :=
  convexHull ℝ (M.vertices i '' (s : Set (Fin (d+1))))
def physicalFace (i : Fin M.n) (s : Finset (Fin (d+1))) : Set (E d) :=
  (M.T i).forward '' M.referenceFace i s

def FaceToFace : Prop := ∀ i j : Fin M.n, i ≠ j →
    ∃ s t : Finset (Fin (d+1)), (M.T i).cell ∩ (M.T j).cell = M.physicalFace i s ∧
      (M.T i).cell ∩ (M.T j).cell = M.physicalFace j t

def BoundaryFitted : Prop := ∀ x ∈ frontier (D : Set (E d)), ∃ i s, x ∈ M.physicalFace i s ∧
    M.physicalFace i s ⊆ frontier (D : Set (E d))

/-- Full shared maps agree under an affine reference-face identification.
Equality of curved face sets alone is not this property. -/
def CompatibleMaps : Prop := ∀ i j : Fin M.n, i ≠ j → ∀ s t,
    M.physicalFace i s = (M.T i).cell ∩ (M.T j).cell →
    M.physicalFace j t = (M.T i).cell ∩ (M.T j).cell →
    ∃ A : E d →ᵃ[ℝ] E d, BijOn A (M.referenceFace i s) (M.referenceFace j t) ∧
      EqOn ((M.T j).forward ∘ A) (M.T i).forward (M.referenceFace i s)

def diameterValues : Set ℝ := range (fun i => Metric.diam (M.T i).cell)
def minDiameter : ℝ := sInf M.diameterValues
def maxDiameter : ℝ := sSup M.diameterValues

theorem diameterValues_finite : M.diameterValues.Finite := finite_range _
theorem diameterValues_nonempty : M.diameterValues.Nonempty := ⟨_, mem_range_self ⟨0,M.nPos⟩⟩
theorem minDiameter_le_maxDiameter : M.minDiameter ≤ M.maxDiameter := by
  obtain ⟨x,hx⟩ := M.diameterValues_finite.isCompact.exists_isLeast M.diameterValues_nonempty
  obtain ⟨y,hy⟩ := M.diameterValues_finite.isCompact.exists_isGreatest M.diameterValues_nonempty
  rw [minDiameter,maxDiameter,hx.csInf_eq,hy.csSup_eq]
  exact hx.2 hy.1

def ShapeBound (κ : ℝ) : Prop := ∀ i, 0 < physicalInradius (M.T i).cell ∧
  Metric.diam (M.T i).cell / physicalInradius (M.T i).cell ≤ κ

/-- Normalization uses the physical diameter of each cell individually. -/
def MetricBounds (L : ℝ) : Prop := 0 < L ∧ ∀ i, ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
    (Metric.diam (M.T i).cell/L)*dist x y ≤ dist ((M.T i).forward x) ((M.T i).forward y) ∧
    dist ((M.T i).forward x) ((M.T i).forward y) ≤ L*Metric.diam (M.T i).cell*dist x y

def WholeMapAffine (i : Fin M.n) : Prop := ∃ A : E d →ᵃ[ℝ] E d, EqOn (M.T i).forward A (M.T i).refCell

def PolynomialGeometry (q : ℕ) : Prop := ∀ i j, (fun x => (M.T i).forward x j) ∈ totalDegreeSpace d q

-- The polynomial geometry condition above uses the specified global
-- representative. For a merely measurable extension, use the following
-- on-reference condition in public fitted-domain statements instead.
def PolynomialGeometryOn (q : ℕ) : Prop := ∀ i j, ∃ p ∈ totalDegreeSpace d q,
    EqOn (fun x => (M.T i).forward x j) p (M.T i).refCell

theorem ae_cover : ∀ᵐ x ∂volume, x ∈ (D : Set (E d)) → ∃ i, x ∈ (M.T i).cell := by
  apply Filter.Eventually.of_forall
  intro x hx
  have h := subset_closure hx
  rw [M.cover] at h
  exact mem_iUnion.mp h

def stage (degree : Fin M.n → ℕ) : TrialStage d where
  D := D
  bounded := M.bounded
  V := fullMappedP D degree M.T
  finite := fullMappedP_finite D degree M.T M.ae_cover
  supFinite := fullMappedP_sup_ne_top D degree M.T M.ae_cover

def pkStage (k : ℕ) : TrialStage d := M.stage (fun _ => k)
end MappedMesh

/-- Transported inclusion is an independent property of entire spaces;
not isotropic Ritz conjugacy. The actual function-composition identity
must be proved by each direct/prepared/reference-history constructor. -/
structure FullSpaceTransport {D D' : TopologicalSpace.Opens (E d)}
    (M : MappedMesh D) (M' : MappedMesh D') (k : ℕ) where
  map : H01 D →L[ℝ] H01 D'
  forward : E d → E d
  inverse : E d → E d
  forward_inverse : ∀ x, forward (inverse x) = x
  inverse_forward : ∀ x, inverse (forward x) = x
  representation : ∀ u : H01 D, H01_value D' (map u) =ᵐ[volume] (H01_value D u) ∘ inverse
  full_inclusion : ∀ u : (M.pkStage k).V, map u.val ∈ (M'.pkStage k).V

/-- Physical domain nesting and transported nesting are not interchangeable. -/
def ExactTransportCocycle {D : TopologicalSpace.Opens (E d)} (M : ℕ → MappedMesh D) (k : ℕ)
    (P : ∀ i j, i ≤ j → FullSpaceTransport (M i) (M j) k) : Prop :=
  (∀ i, (P i i le_rfl).map = ContinuousLinearMap.id ℝ (H01 D)) ∧
  ∀ i j l (hij : i ≤ j) (hjl : j ≤ l),
    (P i l (hij.trans hjl)).map = (P j l hjl).map.comp (P i j hij).map

/-- Every eventual affine interior statement concerns the prescribed maps. -/
def EventuallyAffineInterior {D : TopologicalSpace.Opens (E d)} (M : ℕ → MappedMesh D) : Prop :=
  ∀ K : Set (E d), IsCompact K → K ⊆ (D : Set (E d)) → ∀ᶠ J in atTop,
    ∀ i : Fin (M J).n, ((M J).T i).cell ∩ K ≠ ∅ → (M J).WholeMapAffine i
end RitzPk
