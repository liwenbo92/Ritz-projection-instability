import RitzMain.Geometry.InterpolationScaling
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic

/-!
Actual positive inscribed balls in affine reference simplices.

The center is the genuine vertex centroid. Its checked interior membership gives
a positive contained closed ball. A finite family has one positive lower radius,
and the actual affine homothety transports that ball to every scaled simplex.
The radius is a proved lower bound, not an asserted optimal inradius or mesh
quality parameter.
-/

set_option autoImplicit false
open Set Metric Filter Topology
open scoped BigOperators

namespace RitzMain.Geometry.AffineInterpolation
noncomputable section

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The actual centroid of the reference vertices, independent of later scales. -/
def referenceCenter (b : AffineBasis ι ℝ E) : E := Finset.univ.centroid ℝ b

omit [FiniteDimensional ℝ E] in
theorem referenceCenter_mem_convexHull (b : AffineBasis ι ℝ E) :
    referenceCenter b ∈ convexHull ℝ (range b) :=
  interior_subset b.centroid_mem_interior_convexHull

omit [FiniteDimensional ℝ E] in
/-- A positive physical closed ball around the centroid lies in the actual
reference simplex. Interior membership is a theorem of the genuine affine basis. -/
theorem exists_centroid_inscribed_closedBall (b : AffineBasis ι ℝ E) :
    ∃ r : ℝ, 0 < r ∧ closedBall (referenceCenter b) r ⊆ convexHull ℝ (range b) := by
  exact Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp b.centroid_mem_interior_convexHull)

omit [FiniteDimensional ℝ E] in
/-- Both a physical center and a positive contained radius are constructed,
rather than assumed as simplex-quality data. -/
theorem exists_inscribed_closedBall (b : AffineBasis ι ℝ E) :
    ∃ c : E, ∃ r : ℝ, 0 < r ∧ c ∈ convexHull ℝ (range b) ∧
      closedBall c r ⊆ convexHull ℝ (range b) := by
  obtain ⟨r, hr, hball⟩ := exists_centroid_inscribed_closedBall b
  exact ⟨referenceCenter b, r, hr, referenceCenter_mem_convexHull b, hball⟩

omit [FiniteDimensional ℝ E] in
/-- Transport an actual contained closed ball by the positive physical
homothety and translation defining the new affine basis. -/
theorem closedBall_subset_scaledTranslatedBasis
    (b : AffineBasis ι ℝ E) {c : E} {r : ℝ}
    (hball : closedBall c r ⊆ convexHull ℝ (range b))
    (v : E) (H : ℝ) (hH : 0 < H) :
    closedBall (v + H • c) (H * r) ⊆
      convexHull ℝ (range (scaledTranslatedBasis b v H hH)) := by
  let T : E →ᵃ[ℝ] E := firstOrderAffine (0 : E) v (H • ContinuousLinearMap.id ℝ E)
  have hT (x : E) : T x = v + H • x := by
    simp [T, firstOrderAffine_apply]
  have hrange : T '' range b = range (scaledTranslatedBasis b v H hH) := by
    ext y
    constructor
    · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, by rw [scaledTranslatedBasis_apply, hT]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨b i, mem_range_self i, by rw [hT, scaledTranslatedBasis_apply]⟩
  have hhull : T '' convexHull ℝ (range b) =
      convexHull ℝ (range (scaledTranslatedBasis b v H hH)) := by
    rw [T.image_convexHull, hrange]
  intro y hy
  let x : E := H⁻¹ • (y - v)
  have halg : x - c = H⁻¹ • (y - (v + H • c)) := by
    dsimp only [x]
    simp only [sub_add_eq_sub_sub, smul_sub, smul_smul, inv_mul_cancel₀ hH.ne', one_smul]
  have hxball : x ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm, halg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hH)]
    have hybound : ‖y - (v + H • c)‖ ≤ H * r := by
      simpa only [mem_closedBall, dist_eq_norm] using hy
    calc
      H⁻¹ * ‖y - (v + H • c)‖ ≤ H⁻¹ * (H * r) :=
        mul_le_mul_of_nonneg_left hybound (inv_pos.mpr hH).le
      _ = r := by rw [← mul_assoc, inv_mul_cancel₀ hH.ne', one_mul]
  rw [← hhull]
  refine ⟨x, hball hxball, ?_⟩
  rw [hT]
  simp only [x, smul_smul, mul_inv_cancel₀ hH.ne', one_smul, add_sub_cancel]

omit [FiniteDimensional ℝ E] in
/-- A fixed finite reference family has a positive inscribed-radius lower bound
selected before every reference, translation and positive scale. The centers are
the fixed reference centroids transported by the actual physical homothety. -/
theorem exists_finite_reference_inscribed_ball {κ : Type*} [Fintype κ]
    (bases : κ → AffineBasis ι ℝ E) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : κ, ∀ v : E, ∀ H : ℝ, ∀ hH : 0 < H,
      (v + H • referenceCenter (bases q)) ∈
        convexHull ℝ (range (scaledTranslatedBasis (bases q) v H hH)) ∧
      closedBall (v + H • referenceCenter (bases q)) (H * r) ⊆
        convexHull ℝ (range (scaledTranslatedBasis (bases q) v H hH)) := by
  classical
  choose radii hpos hballs using fun q : κ => exists_centroid_inscribed_closedBall (bases q)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ q : κ, r < radii q := by
    apply Filter.eventually_all.mpr
    intro q
    have hq : ∀ᶠ r : ℝ in 𝓝 (0 : ℝ), r < radii q := Iio_mem_nhds (hpos q)
    exact hq.filter_mono nhdsWithin_le_nhds
  have hpositive : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hradii⟩ := (hpositive.and hsmall).exists
  refine ⟨r, hr, ?_⟩
  intro q v H hH
  have hball : closedBall (referenceCenter (bases q)) r ⊆ convexHull ℝ (range (bases q)) :=
    (closedBall_subset_closedBall (hradii q).le).trans (hballs q)
  have hscaled := closedBall_subset_scaledTranslatedBasis (bases q) hball v H hH
  exact ⟨hscaled (mem_closedBall_self (mul_nonneg hH.le hr.le)), hscaled⟩

end
end RitzMain.Geometry.AffineInterpolation
