import RitzMain.Analysis.BarycentricGradients
import Mathlib.LinearAlgebra.Matrix.PosDef

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Matrix

variable {d : ℕ}

def affineBasisHull (b : AffineBasis (Fin (d + 1)) ℝ (E d)) : Set (E d) :=
  convexHull ℝ (range b)

theorem affineBasisHull_isCompact (b : AffineBasis (Fin (d + 1)) ℝ (E d)) :
    IsCompact (affineBasisHull b) :=
  (finite_range b).isCompact_convexHull ℝ

theorem affineBasisHull_volume_ne_top (b : AffineBasis (Fin (d + 1)) ℝ (E d)) :
    volume (affineBasisHull b) ≠ ∞ :=
  (affineBasisHull_isCompact b).isBounded.measure_lt_top.ne

theorem affineBasisHull_interior_nonempty (b : AffineBasis (Fin (d + 1)) ℝ (E d)) :
    (interior (affineBasisHull b)).Nonempty :=
  ⟨Finset.univ.centroid ℝ b, b.centroid_mem_interior_convexHull⟩

theorem affineBasisHull_volume_pos (b : AffineBasis (Fin (d + 1)) ℝ (E d)) :
    0 < volume (affineBasisHull b) :=
  measure_pos_of_nonempty_interior volume (affineBasisHull_interior_nonempty b)

theorem affineBasisHull_volume_real_pos (b : AffineBasis (Fin (d + 1)) ℝ (E d)) :
    0 < volume.real (affineBasisHull b) := by
  exact ENNReal.toReal_pos (affineBasisHull_volume_pos b).ne'
    (affineBasisHull_volume_ne_top b)

theorem affineBasisHull_subset_closure_interior
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) :
    affineBasisHull b ⊆ closure (interior (affineBasisHull b)) := by
  change convexHull ℝ (range b) ⊆ closure (interior (convexHull ℝ (range b)))
  rw [(convex_convexHull ℝ (range b)).closure_interior_eq_closure_of_nonempty_interior
    (affineBasisHull_interior_nonempty b)]
  exact subset_closure

/-- On a full simplex, AE agreement of actual affine maps determines all
their values, including the vertices; this is not an L2 point evaluation. -/
theorem affineBasisHull_affine_eq_of_ae_eq
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (a e : E d →ᵃ[ℝ] ℝ)
    (hae : a =ᵐ[volume.restrict (affineBasisHull b)] e) : a = e := by
  have hpoint : EqOn a e (affineBasisHull b) :=
    eqOn_of_ae_eq hae a.continuous_of_finiteDimensional.continuousOn
      e.continuous_of_finiteDimensional.continuousOn
      (affineBasisHull_subset_closure_interior b)
  apply AffineMap.ext_on b.tot
  intro x hx
  exact hpoint (subset_convexHull ℝ (range b) hx)

theorem H01_affine_basis_representative_unique
    (Ω : TopologicalSpace.Opens (E d)) (u : H01 Ω)
    (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (a e : E d →ᵃ[ℝ] ℝ)
    (ha : H01_value Ω u =ᵐ[volume.restrict (affineBasisHull b)] a)
    (he : H01_value Ω u =ᵐ[volume.restrict (affineBasisHull b)] e) : a = e :=
  affineBasisHull_affine_eq_of_ae_eq b a e (ha.symm.trans he)

end RitzMain.Analysis.Sobolev
