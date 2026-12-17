import RitzMain.Geometry.InterpolationScaling
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-!
Uniform physical size bounds for a fixed finite family of affine reference bases.

The constants are constructed from actual reference-vertex distances. Convexity
of physical closed balls transfers the pairwise bound to every point of the
simplex. No mesh, ordered refinement, diameter surrogate, or inradius bound is
an input.
-/

set_option autoImplicit false
open Set Metric
open scoped BigOperators

namespace RitzMain.Geometry.AffineInterpolation
noncomputable section

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- An actual common vertex-pair bound controls distance from each vertex to
every point of their convex hull, by convexity of its physical closed ball. -/
theorem vertex_distance_bound_on_convexHull {p : ι → E} {R : ℝ}
    (hpair : ∀ i j, ‖p i - p j‖ ≤ R) {x : E}
    (hx : x ∈ convexHull ℝ (range p)) (i : ι) : ‖p i - x‖ ≤ R := by
  have hvertices : range p ⊆ closedBall (p i) R := by
    rintro _ ⟨j, rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    exact hpair j i
  have hxball : x ∈ closedBall (p i) R :=
    convexHull_min hvertices (convex_closedBall (p i) R) hx
  rw [mem_closedBall, dist_eq_norm] at hxball
  exact (norm_sub_rev _ _).trans_le hxball

omit [FiniteDimensional ℝ E] in
/-- One positive size constant is fixed before every reference choice,
translation and positive physical homothety. Empty reference families are allowed. -/
theorem exists_finite_reference_vertex_distance_bound {κ : Type*} [Fintype κ]
    (bases : κ → AffineBasis ι ℝ E) :
    ∃ D : ℝ, 0 < D ∧ ∀ q : κ, ∀ v : E, ∀ H : ℝ, ∀ hH : 0 < H,
      (∀ i j, ‖scaledTranslatedBasis (bases q) v H hH i -
          scaledTranslatedBasis (bases q) v H hH j‖ ≤ D * H) ∧
      (∀ x ∈ convexHull ℝ (range (scaledTranslatedBasis (bases q) v H hH)), ∀ i,
        ‖scaledTranslatedBasis (bases q) v H hH i - x‖ ≤ D * H) := by
  classical
  let total : ℝ := ∑ q : κ, ∑ i : ι, ∑ j : ι, ‖bases q i - bases q j‖
  let D : ℝ := 1 + total
  have htotal : 0 ≤ total := Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
  have href (q : κ) (i j : ι) : ‖bases q i - bases q j‖ ≤ D := by
    have hj : ‖bases q i - bases q j‖ ≤ ∑ r : ι, ‖bases q i - bases q r‖ :=
      Finset.single_le_sum (s := Finset.univ)
        (f := fun r : ι => ‖bases q i - bases q r‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)
    have hi : (∑ r : ι, ‖bases q i - bases q r‖) ≤
        ∑ l : ι, ∑ r : ι, ‖bases q l - bases q r‖ :=
      Finset.single_le_sum (s := Finset.univ)
        (f := fun l : ι => ∑ r : ι, ‖bases q l - bases q r‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i)
    have hq : (∑ l : ι, ∑ r : ι, ‖bases q l - bases q r‖) ≤ total :=
      Finset.single_le_sum (s := Finset.univ)
        (f := fun s : κ => ∑ l : ι, ∑ r : ι, ‖bases s l - bases s r‖)
        (fun _ _ => Finset.sum_nonneg (fun _ _ =>
          Finset.sum_nonneg (fun _ _ => norm_nonneg _))) (Finset.mem_univ q)
    dsimp only [D]
    linarith
  refine ⟨D, by dsimp only [D]; linarith, ?_⟩
  intro q v H hH
  have hpair (i j : ι) : ‖scaledTranslatedBasis (bases q) v H hH i -
      scaledTranslatedBasis (bases q) v H hH j‖ ≤ D * H := by
    have halg : scaledTranslatedBasis (bases q) v H hH i -
        scaledTranslatedBasis (bases q) v H hH j = H • (bases q i - bases q j) := by
      rw [scaledTranslatedBasis_apply, scaledTranslatedBasis_apply, smul_sub]
      abel
    rw [halg, norm_smul, Real.norm_eq_abs, abs_of_pos hH]
    exact (mul_le_mul_of_nonneg_left (href q i j) hH.le).trans_eq (mul_comm H D)
  exact ⟨hpair, fun x hx i => vertex_distance_bound_on_convexHull hpair hx i⟩

/-- The size and barycentric-derivative constants for a finite reference family
are chosen together before every reference choice, translation and scale. -/
theorem exists_finite_reference_interpolation_bounds {κ : Type*} [Fintype κ]
    (bases : κ → AffineBasis ι ℝ E) :
    ∃ D : ℝ, 0 < D ∧ ∃ C : ℝ, 0 < C ∧
      ∀ q : κ, ∀ v : E, ∀ H : ℝ, ∀ hH : 0 < H,
        H * (∑ i, ‖coordDerivative (scaledTranslatedBasis (bases q) v H hH) i‖) ≤ C ∧
        (∀ i j, ‖scaledTranslatedBasis (bases q) v H hH i -
            scaledTranslatedBasis (bases q) v H hH j‖ ≤ D * H) ∧
        (∀ x ∈ convexHull ℝ (range (scaledTranslatedBasis (bases q) v H hH)), ∀ i,
          ‖scaledTranslatedBasis (bases q) v H hH i - x‖ ≤ D * H) := by
  obtain ⟨D, hD, hdist⟩ := exists_finite_reference_vertex_distance_bound bases
  obtain ⟨C, hC, hderiv⟩ := exists_finite_reference_coordDerivative_bound bases
  exact ⟨D, hD, C, hC, fun q v H hH =>
    ⟨hderiv q v H hH, (hdist q v H hH).1, (hdist q v H hH).2⟩⟩

end
end RitzMain.Geometry.AffineInterpolation
