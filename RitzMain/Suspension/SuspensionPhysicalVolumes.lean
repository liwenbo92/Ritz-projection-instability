import RitzMain.Analysis.BarycentricStiffness
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Logic.Relation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.BigOperators.Fin
import RitzMain.Suspension.SuspensionEnergyNormalization
import RitzMain.Suspension.EdgeSplitCoverage
import RitzMain.Geometry.SimplexFaceCut
import RitzMain.Geometry.SupportingFaceCover
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import RitzMain.Geometry.SimplicialComplexFromCells
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import RitzMain.Geometry.EuclideanSimilarityEnergy
import RitzMain.Geometry.ConeHullGeometry
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.Determinant

set_option autoImplicit false
noncomputable section

namespace RitzMain.Analysis.Sobolev
open Set MeasureTheory
open RitzMain.Geometry.OrderedRefinement

variable {d : ℕ}

theorem affineBasisHulls_aedisjoint_of_common_face
    (b c : AffineBasis (Fin (d + 1)) ℝ (E d))
    (hinter : affineBasisHull b ∩ affineBasisHull c =
      convexHull ℝ (range b ∩ range c)) (hne : range b ≠ range c) :
    AEDisjoint volume (affineBasisHull b) (affineBasisHull c) := by
  have missing (p q : AffineBasis (Fin (d + 1)) ℝ (E d))
      (h : affineBasisHull p ∩ affineBasisHull q = convexHull ℝ (range p ∩ range q))
      (k : Fin (d + 1)) (hk : p k ∉ range q) : AEDisjoint volume (affineBasisHull p) (affineBasisHull q) := by
    change volume (affineBasisHull p ∩ affineBasisHull q) = 0
    rw [h]
    refine measure_mono_null ?_ ((convex_convexHull ℝ (range p)).addHaar_frontier volume)
    intro x hx
    refine ⟨subset_closure (convexHull_mono inter_subset_left hx), ?_⟩
    intro hi
    rw [p.interior_convexHull] at hi
    let J : Set (Fin (d + 1)) := p ⁻¹' range q
    have hj : range p ∩ range q = p '' J := by
      ext y
      constructor
      · rintro ⟨⟨i, rfl⟩, hz⟩
        exact ⟨i, hz, rfl⟩
      · rintro ⟨i, hz, rfl⟩
        exact ⟨mem_range_self i, hz⟩
    rw [hj] at hx
    exact (not_lt_of_ge (coord_eq_zero_on_vertex_face p J hx hk).le) (hi k)
  by_cases hsub : range b ⊆ range c
  · have hnot : ¬ range c ⊆ range b := fun h' => hne (Subset.antisymm hsub h')
    obtain ⟨x, ⟨k, rfl⟩, hk⟩ := not_subset.mp hnot
    exact (missing c b (by rw [inter_comm (affineBasisHull c), hinter, inter_comm]) k hk).symm
  · obtain ⟨x, ⟨k, rfl⟩, hk⟩ := not_subset.mp hsub
    exact missing b c hinter k hk

theorem volumeReal_iUnion_of_compact_euclidean {J : Type*} [Fintype J] (cells : J → Set (E d))
    (hc : ∀ j, IsCompact (cells j))
    (hd : Pairwise (fun i j => AEDisjoint (volume : Measure (E d)) (cells i) (cells j))) :
    volume.real (⋃ j, cells j) = ∑ j, volume.real (cells j) := by
  simp only [measureReal_def, measure_iUnion₀ hd (fun j => (hc j).isClosed.measurableSet.nullMeasurableSet),
    tsum_fintype, ENNReal.toReal_sum (fun j _ => (hc j).measure_ne_top)]

end RitzMain.Analysis.Sobolev
