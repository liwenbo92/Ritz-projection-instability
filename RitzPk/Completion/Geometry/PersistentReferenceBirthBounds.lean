import RitzPk.Completion.Geometry.PersistentReferenceGridAlgebra
import RitzPk.Completion.Geometry.UniformFixedReferenceGrids

/-!
# One creation-time shape comparison for every descendant

A shape-regular birth simplex controls its cumulative-coordinate linear
map relative to its actual diameter, uniformly over every vertex order.
The exact descendant chart identity then introduces only one positive
scalar and one isometric coordinate permutation. Genuine inscribed
balls give actual diameter and inradius estimates. The constants are
chosen before the birth simplex and before the number of refinements.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.AffineInterpolation
open Set Metric
open scoped Classical

variable {d : ℕ}

/-- This uniformity includes every ordering of every birth simplex.
It follows from the actual physical inradius bound, not from finiteness
of one stage's list of birth cells. -/
theorem exists_birth_linear_bounds (hd : 0 < d) (κ : ℝ) (hκ : 0 < κ) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ b : AffineBasis (Fin (d+1)) ℝ (E d),
        0 < physicalInradius (affineBasisHull b) →
        diam (affineBasisHull b) / physicalInradius (affineBasisHull b) ≤ κ →
        ∀ z : Fin d → ℝ,
          (m * diam (affineBasisHull b)) * ‖z‖ ≤ ‖macroLinearEquiv b z‖ ∧
          ‖macroLinearEquiv b z‖ ≤ (M * diam (affineBasisHull b)) * ‖z‖ := by
  let q := AffineSimplexNormalization.referenceBasis d
  obtain ⟨L, hL, hnormal⟩ :=
    AffineSimplexNormalization.exists_uniform_normalization hd q κ hκ
  obtain ⟨mq, Mq, hmq, hMq, hq⟩ :=
    exists_macroLinearEquiv_uniform_bounds (fun _ : Unit => q)
  refine ⟨mq/L, L*Mq, div_pos hmq hL, mul_pos hL hMq, ?_⟩
  intro b hin hshape z
  have h := hnormal b hin hshape (macroLinearEquiv q z) 0
  have he : AffineSimplexNormalization.basisEquiv q b (macroLinearEquiv q z) -
      AffineSimplexNormalization.basisEquiv q b 0 = macroLinearEquiv b z := by
    calc
      _ = (AffineSimplexNormalization.basisEquiv q b).linear (macroLinearEquiv q z) := by
        simpa only [vsub_eq_sub, sub_zero] using!
          ((AffineSimplexNormalization.basisEquiv q b).toAffineMap.linearMap_vsub
            (macroLinearEquiv q z) 0).symm
      _ = _ := FixedGrid.basisEquiv_macroLinear q b z
  simp only [dist_eq_norm, sub_zero, he] at h
  constructor
  · calc
      ((mq/L) * diam (affineBasisHull b)) * ‖z‖ =
          (diam (affineBasisHull b)/L) * (mq*‖z‖) := by ring
      _ ≤ (diam (affineBasisHull b)/L) * ‖macroLinearEquiv q z‖ :=
        mul_le_mul_of_nonneg_left (hq () z).1 (div_nonneg diam_nonneg hL.le)
      _ ≤ _ := h.1
  · calc
      _ ≤ (L*diam (affineBasisHull b)) * ‖macroLinearEquiv q z‖ := h.2
      _ ≤ (L*diam (affineBasisHull b)) * (Mq*‖z‖) :=
        mul_le_mul_of_nonneg_left (hq () z).2 (mul_nonneg hL.le diam_nonneg)
      _ = _ := by ring

/-- A dimension-dependent reference ball converts scale-relative linear
bounds into actual size and shape bounds. The same ball works for every
simplex, order, and refinement history. -/
theorem exists_scale_linear_shape_bounds (hd : 0 < d)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    ∃ a b κ : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧
      ∀ (B : AffineBasis (Fin (d+1)) ℝ (E d)) (H : ℝ), 0 < H →
        (∀ z : Fin d → ℝ,
          (m*H)*‖z‖ ≤ ‖macroLinearEquiv B z‖ ∧
          ‖macroLinearEquiv B z‖ ≤ (M*H)*‖z‖) →
        a*H ≤ diam (affineBasisHull B) ∧
        diam (affineBasisHull B) ≤ b*H ∧
        0 < physicalInradius (affineBasisHull B) ∧
        diam (affineBasisHull B) / physicalInradius (affineBasisHull B) ≤ κ := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  let q := chainBasis (Equiv.refl (Fin d))
  let S := convexHull ℝ (range q)
  obtain ⟨r, hr, hball⟩ := exists_centroid_inscribed_closedBall q
  let Dref := diam S + 1
  have hDref : 0 < Dref := by dsimp only [Dref]; positivity
  have hSbounded : Bornology.IsBounded S := ((finite_range q).isCompact_convexHull ℝ).isBounded
  refine ⟨2*m*r, M*Dref, (M*Dref)/(m*r), by positivity, by positivity, by positivity, ?_⟩
  intro B H hH hlinear
  let T := macroLinearEquiv B
  let w := B 0
  let c := affineLinear T w (referenceCenter q)
  have himage : affineLinear T w '' S = affineBasisHull B := by
    rw [show affineLinear T w = macroReferenceMap B from
      (macroReferenceMap_eq_affineLinear B).symm]
    change macroReferenceMap B '' convexHull ℝ (range (chainBasis (Equiv.refl (Fin d)))) = _
    rw [convexHull_chainBasis_eq_orderedUnitSimplex,
      macroReferenceMap_image_orderedUnitSimplex]
    rfl
  have hbounded : Bornology.IsBounded (affineBasisHull B) :=
    (affineBasisHull_isCompact B).isBounded
  have hne : (affineBasisHull B).Nonempty :=
    (affineBasisHull_interior_nonempty B).mono interior_subset
  have hcontained : closedBall c ((m*r)*H) ⊆ affineBasisHull B := by
    have h := affineLinear_closedBall_subset_image T w (mul_pos hm hH)
      (fun z => (hlinear z).1) hball
    have he : (m*H)*r = (m*r)*H := by ring
    rw [← himage]
    simpa only [he, c] using! h
  have hupper : diam (affineBasisHull B) ≤ (M*Dref)*H := by
    rw [← himage]
    calc
      _ ≤ (M*H)*diam S := affineLinear_image_diam_le T w hSbounded
        (M := ⟨M*H, (mul_pos hM hH).le⟩) (fun z => (hlinear z).2)
      _ ≤ (M*H)*Dref := mul_le_mul_of_nonneg_left
        (by dsimp only [Dref]; linarith) (mul_pos hM hH).le
      _ = _ := by ring
  have hlower : (2*m*r)*H ≤ diam (affineBasisHull B) := by
    have h := Metric.diam_mono hcontained hbounded
    rw [Metric.diam_closedBall_eq c (mul_pos (mul_pos hm hr) hH).le] at h
    convert h using 1 <;> ring
  have hshape := physical_shape_ratio_of_closedBall hne hbounded hH
    (mul_pos hm hr) (mul_pos hM hDref) hupper hcontained
  exact ⟨hlower, hupper, hshape.1, hshape.2⟩

/-- Uniform genuine descendant geometry depends only on the birth shape.
The scale is the product of all dyadic steps; the actual birth diameter
is multiplied once. This theorem does not assume or conclude a complete
mesh family or a fresh-host schedule. -/
theorem exists_birth_descendant_bounds (hd : 0 < d) (κbirth : ℝ)
    (hκbirth : 0 < κbirth) :
    ∃ a b κ : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧
      ∀ (birth : AffineBasis (Fin (d+1)) ℝ (E d)),
        0 < physicalInradius (affineBasisHull birth) →
        diam (affineBasisHull birth) / physicalInradius (affineBasisHull birth) ≤ κbirth →
        ∀ B : BirthDescendant birth,
          a * (B.coordinates.scale * diam (affineBasisHull birth)) ≤
            diam (affineBasisHull B.basis) ∧
          diam (affineBasisHull B.basis) ≤
            b * (B.coordinates.scale * diam (affineBasisHull birth)) ∧
          0 < physicalInradius (affineBasisHull B.basis) ∧
          diam (affineBasisHull B.basis) / physicalInradius (affineBasisHull B.basis) ≤ κ := by
  obtain ⟨m, M, hm, hM, hbirth⟩ := exists_birth_linear_bounds hd κbirth hκbirth
  obtain ⟨a, b, κ, ha, hb, hκ, hshape⟩ := exists_scale_linear_shape_bounds hd hm hM
  refine ⟨a, b, κ, ha, hb, hκ, ?_⟩
  intro birth hin hratio B
  have hdiam : 0 < diam (affineBasisHull birth) :=
    (AffineSimplexNormalization.physical_ball_of_shape hd birth hκbirth hin hratio).1
  apply hshape B.basis (B.coordinates.scale * diam (affineBasisHull birth))
    (mul_pos B.coordinates.scale_pos hdiam)
  intro z
  have h := B.linear_bounds (hbirth birth hin hratio) z
  convert h using 1 <;> ring

end RitzPk.Completion.Geometry.PersistentReference
