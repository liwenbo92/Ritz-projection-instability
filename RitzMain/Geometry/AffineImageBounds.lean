import RitzMain.Geometry.AffineInterpolation
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Module.Convex

/-!
Actual physical ball and diameter bounds under an invertible affine map.
The image is the set-theoretic image of the physical carrier. Norm bounds are
transported through the real linear equivalence and its actual inverse; no
image inradius or simplex-quality conclusion is assumed.
-/

set_option autoImplicit false
open Set Metric
open scoped NNReal

namespace RitzMain.Geometry
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def affineLinear (T : E ≃L[ℝ] F) (a : F) : E →ᵃ[ℝ] F :=
  AffineInterpolation.firstOrderAffine (0 : E) a T.toContinuousLinearMap

@[simp] theorem affineLinear_apply (T : E ≃L[ℝ] F) (a : F) (x : E) :
    affineLinear T a x = a + T x := by simp [affineLinear]

theorem affineLinear_bijective (T : E ≃L[ℝ] F) (a : F) :
    Function.Bijective (affineLinear T a) := by
  constructor
  · intro x y hxy
    apply T.injective
    simpa only [affineLinear_apply, add_right_inj] using hxy
  · intro y
    refine ⟨T.symm (y - a), ?_⟩
    rw [affineLinear_apply, T.apply_symm_apply]
    abel

theorem affineLinear_lipschitz_of_bound (T : E ≃L[ℝ] F) (a : F) {M : ℝ≥0}
    (hM : ∀ x, ‖T x‖ ≤ (M : ℝ) * ‖x‖) : LipschitzWith M (affineLinear T a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hid : affineLinear T a x - affineLinear T a y = T (x - y) := by
    rw [affineLinear_apply, affineLinear_apply, map_sub]
    abel
  simpa only [dist_eq_norm, hid] using hM (x - y)

theorem affineLinear_image_bounded (T : E ≃L[ℝ] F) (a : F) {S : Set E}
    (hS : Bornology.IsBounded S) : Bornology.IsBounded (affineLinear T a '' S) :=
  (affineLinear_lipschitz_of_bound T a (M := ‖T.toContinuousLinearMap‖₊)
    T.toContinuousLinearMap.le_opNorm).isBounded_image hS

theorem affineLinear_image_diam_le (T : E ≃L[ℝ] F) (a : F) {S : Set E}
    (hS : Bornology.IsBounded S) {M : ℝ≥0} (hM : ∀ x, ‖T x‖ ≤ (M : ℝ) * ‖x‖) :
    diam (affineLinear T a '' S) ≤ (M : ℝ) * diam S :=
  (affineLinear_lipschitz_of_bound T a hM).diam_image_le S hS

/-- An actual contained physical ball survives an affine map with positive
norm lower bound. The preimage is constructed with the actual linear inverse. -/
theorem affineLinear_closedBall_subset_image (T : E ≃L[ℝ] F) (a : F)
    {S : Set E} {c : E} {r μ : ℝ} (hμ : 0 < μ)
    (hT : ∀ v, μ * ‖v‖ ≤ ‖T v‖) (hball : closedBall c r ⊆ S) :
    closedBall (affineLinear T a c) (μ * r) ⊆ affineLinear T a '' S := by
  intro y hy
  let x := T.symm (y - a)
  have hTx : T (x - c) = y - affineLinear T a c := by
    rw [map_sub, show T x = y - a from T.apply_symm_apply _ , affineLinear_apply]
    abel
  have hnorm : ‖y - affineLinear T a c‖ ≤ μ * r := by
    simpa only [mem_closedBall, dist_eq_norm] using hy
  have hxball : x ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]
    have hl := hT (x - c)
    rw [hTx] at hl
    nlinarith
  refine ⟨x, hball hxball, ?_⟩
  rw [affineLinear_apply, show T x = y - a from T.apply_symm_apply _]
  abel

/-- Affine images commute with the actual convex hull of a vertex family. -/
theorem affineLinear_image_range {ι : Type*} (T : E ≃L[ℝ] F) (a : F) (p : ι → E) :
    affineLinear T a '' range p = range (affineLinear T a ∘ p) := by
  ext y
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨p i, mem_range_self i, rfl⟩

theorem affineLinear_image_convexHull {ι : Type*} (T : E ≃L[ℝ] F) (a : F) (p : ι → E) :
    affineLinear T a '' convexHull ℝ (range p) =
      convexHull ℝ (range (affineLinear T a ∘ p)) := by
  rw [(affineLinear T a).image_convexHull, affineLinear_image_range]

/-- The physical image vertices form a genuine full affine basis. -/
def affineImageBasis {ι : Type*} (b : AffineBasis ι ℝ E) (T : E ≃L[ℝ] F) (a : F) :
    AffineBasis ι ℝ F where
  toFun := affineLinear T a ∘ b
  ind' := b.ind.map' (affineLinear T a) (affineLinear_bijective T a).1
  tot' := by
    rw [← affineLinear_image_range]
    exact (affineLinear T a).span_eq_top_of_surjective (affineLinear_bijective T a).2 b.tot

@[simp] theorem affineImageBasis_apply {ι : Type*} (b : AffineBasis ι ℝ E)
    (T : E ≃L[ℝ] F) (a : F) (i : ι) : affineImageBasis b T a i = affineLinear T a (b i) := rfl

theorem affineImageBasis_carrier {ι : Type*} (b : AffineBasis ι ℝ E)
    (T : E ≃L[ℝ] F) (a : F) :
    convexHull ℝ (range (affineImageBasis b T a)) =
      affineLinear T a '' convexHull ℝ (range b) :=
  (affineLinear_image_convexHull T a b).symm

end
end RitzMain.Geometry
