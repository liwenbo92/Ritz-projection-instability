import RitzPk.Completion.Public.PolynomialPhysicalHistory
import RitzPk.Completion.Public.AvailableHostMappedCertificate
import RitzPk.Completion.Core.AffineInsertionScales
import RitzPk.Completion.Geometry.FixedChartTopology
import RitzMain.Geometry.PhysicalSimilarityInradius

/-! A single geometric interface for insertions at the actual creation time.
The same placed cells are retained on both sides of the physical lift.
The exterior argument works even for a nonaffine exterior cell. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory RitzPk.Completion.Geometry
open scoped Topology Classical ENNReal Distributions

variable {d n k : ℕ}

/-- Reference interiors are dense after applying the chart.  We only
need continuity on the closed simplex, even at a physical crack. -/
theorem dense_forward_interior {D : TopologicalSpace.Opens (E d)}
    (M : MappedMesh D) (i : Fin M.n) :
    (M.T i).cell ⊆ closure ((M.T i).forward '' interior (M.T i).refCell) := by
  have he : closure (interior (M.T i).refCell) = (M.T i).refCell := by
    rw [← FixedChart.referenceBasis_hull]
    exact Set.Subset.antisymm
      ((closure_mono interior_subset).trans_eq
        (affineBasisHull_isCompact (FixedChart.referenceBasis M i)).isClosed.closure_eq)
      (affineBasisHull_subset_closure_interior (FixedChart.referenceBasis M i))
  have hc := ((M.T i).forwardCont.mono he.subset).image_closure
  rw [he, FixedChart.forward_image] at hc
  exact hc

theorem retained_dichotomy {D U : TopologicalSpace.Opens (E d)}
    (N : BoundaryFittedMesh U) (M : MappedMesh D) (hf : M.FaceToFace)
    (index : simplicialTopCells N.complex → Fin M.n)
    (image : ∀ s, (M.T (index s)).cell = simplicialTopCellHull N.complex s)
    (aff : ∀ s, M.WholeMapAffine (index s)) (i : Fin M.n) :
    (∃ s : simplicialTopCells N.complex, (M.T i).cell =
      simplicialTopCellHull N.complex s ∧ M.WholeMapAffine i) ∨
      Disjoint (M.T i).cell (U : Set (E d)) := by
  by_cases hi : i ∈ range index
  · obtain ⟨s, rfl⟩ := hi
    exact Or.inl ⟨s, image s, aff s⟩
  refine Or.inr (Set.disjoint_left.mpr ?_)
  intro x hx hxU
  obtain ⟨y, hy, z, hz, rfl⟩ :=
    mem_closure_iff.mp (dense_forward_interior M i hx) _ U.isOpen hxU
  obtain ⟨s, hs⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover U N.complex N.finite_faces N.carrier_eq hy)
  rw [← image s] at hs
  exact FixedChart.referenceInterior_misses_other M hf i (index s)
    (fun h => hi ⟨s, h.symm⟩) hz hs

variable {Ω B D : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k}

/-- Structural choices made before selecting a rate, a clock or a mesh. -/
structure Calibration (H : PersistentHistoryConstants (n+1) k)
    (B : TopologicalSpace.Opens (E (n+1))) where
  support : Set (E (n+1))
  compact : IsCompact support
  inside : support ⊆ (B : Set (E (n+1)))
  η : ℝ
  η_pos : 0 < η
  shape : ℝ
  shape_pos : 0 < shape
  creation_le : H.creationLower ≤ AffineInsertionScale.minConstant
    (η * H.catalogue.minimum) H.catalogue.ratio H.catalogue.intercept

namespace Calibration

def cost (H : PersistentHistoryConstants (n+1) k) : ℝ :=
  H.catalogue.sourceGradient * ‖compactIndicatorL2
    (closure (H.seed.geometry.outer : Set (E (n+1))))
    (H.catalogue.input 0).bounded.isCompact_closure‖

def base (H : PersistentHistoryConstants (n+1) k) : ℝ :=
  AffineInsertionScale.energyBase H.catalogue.ratio H.catalogue.slope

theorem base_nonneg (H : PersistentHistoryConstants (n+1) k) : 0 ≤ base H :=
  AffineInsertionScale.energyBase_nonneg _ H.catalogue.ratio_pos.le

def structural (A : Calibration H B) : StructuralConstants (n+1) B where
  support := A.support
  compact := A.compact
  inside := A.inside
  signal := H.catalogue.signal * H.catalogue.growth / H.catalogue.reaction
  growth := H.catalogue.growth
  shape := A.shape
  sourceEnergy := AffineInsertionScale.energyConstant A.η (cost H) H.catalogue.ratio
    (H.catalogue.intercept + H.catalogue.slope) (n+1)
  signal_pos := div_pos (mul_pos H.catalogue.signal_pos
    (lt_trans zero_lt_one H.catalogue.growth_gt_one)) H.catalogue.reaction_pos
  growth_gt_one := H.catalogue.growth_gt_one
  shape_pos := A.shape_pos
  sourceEnergy_nonneg := AffineInsertionScale.energyConstant_nonneg _ _ _ _ A.η_pos.le

theorem signal_eq (A : Calibration H B) (j : ℕ) :
    A.structural.signal * A.structural.growth^j * H.catalogue.reaction =
      H.catalogue.signal * H.catalogue.growth^(j+1) := by
  change H.catalogue.signal * H.catalogue.growth / H.catalogue.reaction *
    H.catalogue.growth^j * H.catalogue.reaction = _
  rw [pow_succ]
  field_simp [H.catalogue.reaction_pos.ne']
  <;> ring

theorem scale_pos (A : Calibration H B) (m : ℕ) : 0 < dyadic m * A.η :=
  mul_pos (dyadic_pos m) A.η_pos

def placed (A : Calibration H B) (j m : ℕ) (c : E (n+1)) :=
  affinePlacedMesh (H.catalogue.input (j+1)).mesh c (A.scale_pos m)

end Calibration

structure RetainedPatch (A : Calibration H B) (j m : ℕ)
    (U : MappedMesh Ω) (M : MappedMesh D) (e : Fin U.n ≃ Fin M.n) where
  center : E (n+1)
  body : physicalSectionScale center (dyadic m * A.η) ''
    closure (H.seed.geometry.outer : Set (E (n+1))) ⊆ A.support
  embed : simplicialTopCells (A.placed j m center).complex ↪ Fin U.n
  sourceCell : ∀ t, (U.T (embed t)).cell =
    simplicialTopCellHull (A.placed j m center).complex t
  targetCell : ∀ t, (M.T (e (embed t))).cell =
    simplicialTopCellHull (A.placed j m center).complex t
  affine : ∀ t, M.WholeMapAffine (e (embed t))

theorem catalogue_outer_nonempty (H : PersistentHistoryConstants (n+1) k) :
    (H.seed.geometry.outer : Set (E (n+1))).Nonempty :=
  H.seed.geometry.parentNonempty.mono (subset_closure.trans H.seed.geometry.parentCompactInOuter)

theorem catalogue_support (H : PersistentHistoryConstants (n+1) k) (j : ℕ) :
    tsupport ((H.catalogue.input j).w : E (n+1) → ℝ) ⊆
      closure (H.seed.geometry.outer : Set (E (n+1))) :=
  (H.catalogue.supported j).trans (H.seed.geometry.parentCompactInOuter.trans subset_closure)

end RitzPk.Completion.Public.PolynomialHistory
