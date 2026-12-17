import RitzMain.Geometry.PhysicalInradius
import RitzMain.Geometry.FittedSeedMacroReplacement
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Data.Real.Pointwise

/-!
Physical closed-ball radii, inradius and diameter under scalar similarities.

The inradius is the existing supremum of radii of actual contained closed
balls. Its scaling proof transports those balls and their radii, then applies
the supremum identity to the nonempty bounded radius set. Translation is an
actual isometry. Positive shape ratios are compared only after positivity of
the physical inradii is established. The final adapters use the literal space
of similaritySeedInMacro. No arbitrary affine map or energy claim is involved.
-/

set_option autoImplicit false
open Set Metric
open scoped Pointwise

namespace RitzMain.Geometry
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem closedBall_smul_of_pos (ρ : ℝ) (hρ : 0 < ρ) (c : E) (r : ℝ) :
    ρ • closedBall c r = closedBall (ρ • c) (ρ * r) := by
  rw [smul_closedBall' hρ.ne', Real.norm_of_nonneg hρ.le]

/-- Positive multiplication of a radius is admissible exactly when its
unscaled radius is realized by an actual contained physical closed ball. -/
theorem mul_mem_inscribedRadii_smul_iff (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) (r : ℝ) :
    ρ * r ∈ inscribedRadii (ρ • S) ↔ r ∈ inscribedRadii S := by
  constructor
  · rintro ⟨hr, c, hball⟩
    refine ⟨(mul_nonneg_iff_of_pos_left hρ).mp hr, ρ⁻¹ • c, ?_⟩
    have hinv : ρ⁻¹ • closedBall c (ρ * r) ⊆ ρ⁻¹ • (ρ • S) := Set.smul_set_mono hball
    rw [closedBall_smul_of_pos ρ⁻¹ (inv_pos.mpr hρ), smul_smul,
      inv_mul_cancel₀ hρ.ne', one_smul] at hinv
    simpa only [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul] using hinv
  · rintro ⟨hr, c, hball⟩
    refine ⟨mul_nonneg hρ.le hr, ρ • c, ?_⟩
    have hscaled : ρ • closedBall c r ⊆ ρ • S := Set.smul_set_mono hball
    rwa [closedBall_smul_of_pos ρ hρ] at hscaled

theorem inscribedRadii_smul (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) :
    inscribedRadii (ρ • S) = ρ • inscribedRadii S := by
  ext r
  constructor
  · intro hr
    refine ⟨ρ⁻¹ * r, ?_, ?_⟩
    · apply (mul_mem_inscribedRadii_smul_iff S ρ hρ (ρ⁻¹ * r)).mp
      simpa only [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul] using hr
    · change ρ * (ρ⁻¹ * r) = r
      simp only [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
  · rintro ⟨r, hr, rfl⟩
    exact (mul_mem_inscribedRadii_smul_iff S ρ hρ r).mpr hr

omit [NormedSpace ℝ E] in
theorem inscribedRadii_image_isometryEquiv (S : Set E) (e : E ≃ᵢ E) :
    inscribedRadii (e '' S) = inscribedRadii S := by
  ext r
  constructor
  · rintro ⟨hr, c, hball⟩
    refine ⟨hr, e.symm c, ?_⟩
    have h : e.symm '' closedBall c r ⊆ e.symm '' (e '' S) := Set.image_mono hball
    simpa only [IsometryEquiv.image_closedBall, Set.image_image, Function.comp_def,
      IsometryEquiv.symm_apply_apply, Set.image_id'] using h
  · rintro ⟨hr, c, hball⟩
    refine ⟨hr, e c, ?_⟩
    have h : e '' closedBall c r ⊆ e '' S := Set.image_mono hball
    simpa only [IsometryEquiv.image_closedBall] using h

omit [NormedSpace ℝ E] in
theorem physicalInradius_image_isometryEquiv (S : Set E) (e : E ≃ᵢ E) :
    physicalInradius (e '' S) = physicalInradius S := by
  unfold physicalInradius
  rw [inscribedRadii_image_isometryEquiv S e]

omit [NormedSpace ℝ E] in
theorem inscribedRadii_translate (S : Set E) (c : E) :
    inscribedRadii ((fun x : E => c + x) '' S) = inscribedRadii S :=
  inscribedRadii_image_isometryEquiv S (IsometryEquiv.addLeft c)

omit [NormedSpace ℝ E] in
theorem physicalInradius_translate (S : Set E) (c : E) :
    physicalInradius ((fun x : E => c + x) '' S) = physicalInradius S :=
  physicalInradius_image_isometryEquiv S (IsometryEquiv.addLeft c)

omit [NormedSpace ℝ E] in
theorem diam_translate (S : Set E) (c : E) :
    Metric.diam ((fun x : E => c + x) '' S) = Metric.diam S :=
  (IsometryEquiv.addLeft c).diam_image S

theorem diam_smul_of_pos (S : Set E) (ρ : ℝ) (hρ : 0 < ρ) :
    Metric.diam (ρ • S) = ρ * Metric.diam S := by
  rw [diam_smul₀, Real.norm_of_nonneg hρ.le]

theorem similarity_image_eq_translate_smul (S : Set E) (c : E) (ρ : ℝ) :
    (fun x : E => c + ρ • x) '' S = (fun x : E => c + x) '' (ρ • S) := by
  change (fun x : E => c + ρ • x) '' S =
    (fun x : E => c + x) '' ((fun x : E => ρ • x) '' S)
  rw [Set.image_image]

theorem diam_similarity (S : Set E) (c : E) (ρ : ℝ) (hρ : 0 < ρ) :
    Metric.diam ((fun x : E => c + ρ • x) '' S) = ρ * Metric.diam S := by
  rw [similarity_image_eq_translate_smul, diam_translate, diam_smul_of_pos S ρ hρ]

variable [Nontrivial E]

/-- The finite real supremum is transported from its actual nonempty bounded
radius set; empty or unbounded totalization is not needed. -/
theorem physicalInradius_smul {S : Set E} (hne : S.Nonempty) (hS : Bornology.IsBounded S)
    (ρ : ℝ) (hρ : 0 < ρ) : physicalInradius (ρ • S) = ρ * physicalInradius S := by
  unfold physicalInradius
  rw [inscribedRadii_smul S ρ hρ]
  exact ((OrderIso.smulRight hρ).map_csSup' (inscribedRadii_nonempty hne)
    (inscribedRadii_bddAbove hS)).symm

theorem physicalInradius_similarity {S : Set E} (hne : S.Nonempty)
    (hS : Bornology.IsBounded S) (c : E) (ρ : ℝ) (hρ : 0 < ρ) :
    physicalInradius ((fun x : E => c + ρ • x) '' S) = ρ * physicalInradius S := by
  rw [similarity_image_eq_translate_smul, physicalInradius_translate, physicalInradius_smul hne hS ρ hρ]

/-- Positivity is an actual contained-ball consequence of nonempty interior. -/
theorem physicalInradius_pos_of_nonempty_interior {S : Set E}
    (hS : Bornology.IsBounded S) (hinterior : (interior S).Nonempty) :
    0 < physicalInradius S := by
  obtain ⟨c, hc⟩ := hinterior
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hc)
  exact physicalInradius_pos_of_closedBall hS hr hball

theorem physical_shape_ratio_similarity {S : Set E} (hne : S.Nonempty)
    (hS : Bornology.IsBounded S) (hpos : 0 < physicalInradius S)
    (c : E) (ρ : ℝ) (hρ : 0 < ρ) :
    0 < physicalInradius ((fun x : E => c + ρ • x) '' S) ∧
      Metric.diam ((fun x : E => c + ρ • x) '' S) /
        physicalInradius ((fun x : E => c + ρ • x) '' S) = Metric.diam S / physicalInradius S := by
  rw [physicalInradius_similarity hne hS c ρ hρ, diam_similarity S c ρ hρ]
  exact ⟨mul_pos hρ hpos, by field_simp [hρ.ne', hpos.ne']⟩

theorem physical_shape_ratio_similarity_of_interior {S : Set E}
    (hS : Bornology.IsBounded S) (hinterior : (interior S).Nonempty)
    (c : E) (ρ : ℝ) (hρ : 0 < ρ) :
    0 < physicalInradius S ∧
      0 < physicalInradius ((fun x : E => c + ρ • x) '' S) ∧
      Metric.diam ((fun x : E => c + ρ • x) '' S) /
        physicalInradius ((fun x : E => c + ρ • x) '' S) = Metric.diam S / physicalInradius S := by
  have hpos := physicalInradius_pos_of_nonempty_interior hS hinterior
  exact ⟨hpos, physical_shape_ratio_similarity (hinterior.mono interior_subset) hS hpos c ρ hρ⟩

namespace Collar
open RitzMain.Geometry.OrderedRefinement

variable {d : ℕ}

/-- The actual seed space from the frozen macro construction has the same
physical inradius scaling as its literal scalar-similar set image. -/
theorem similaritySeedInMacro_physicalInradius
    (D : _root_.Geometry.SimplicialComplex ℝ E) (b : AffineBasis (Fin (d + 1)) ℝ E)
    (hne : D.space.Nonempty) (hbounded : Bornology.IsBounded D.space)
    (ρ : ℝ) (hρ : 0 < ρ) :
    physicalInradius (similaritySeedInMacro D b ρ hρ.ne').space = ρ * physicalInradius D.space := by
  rw [similaritySeedInMacro_space]
  change physicalInradius ((fun x : E => simplexHostCenter b + x) '' (ρ • D.space)) = _
  rw [physicalInradius_translate, physicalInradius_smul hne hbounded ρ hρ]

omit [Nontrivial E] in
theorem similaritySeedInMacro_diam
    (D : _root_.Geometry.SimplicialComplex ℝ E) (b : AffineBasis (Fin (d + 1)) ℝ E)
    (ρ : ℝ) (hρ : 0 < ρ) :
    Metric.diam (similaritySeedInMacro D b ρ hρ.ne').space = ρ * Metric.diam D.space := by
  rw [similaritySeedInMacro_space]
  change Metric.diam ((fun x : E => simplexHostCenter b + x) '' (ρ • D.space)) = _
  rw [diam_translate, diam_smul_of_pos D.space ρ hρ]

theorem similaritySeedInMacro_physical_shape
    (D : _root_.Geometry.SimplicialComplex ℝ E) (b : AffineBasis (Fin (d + 1)) ℝ E)
    (hne : D.space.Nonempty) (hbounded : Bornology.IsBounded D.space)
    (hpos : 0 < physicalInradius D.space) (ρ : ℝ) (hρ : 0 < ρ) :
    0 < physicalInradius (similaritySeedInMacro D b ρ hρ.ne').space ∧
      Metric.diam (similaritySeedInMacro D b ρ hρ.ne').space /
        physicalInradius (similaritySeedInMacro D b ρ hρ.ne').space =
          Metric.diam D.space / physicalInradius D.space := by
  rw [similaritySeedInMacro_physicalInradius D b hne hbounded ρ hρ, similaritySeedInMacro_diam D b ρ hρ]
  exact ⟨mul_pos hρ hpos, by field_simp [hρ.ne', hpos.ne']⟩

/-- Original finite hull data supplies boundedness, nonemptiness and positive
inradius before the actual fitted seed's physical shape ratio is compared. -/
theorem similaritySeedInMacro_physical_shape_of_polytope (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E)))
    (D : _root_.Geometry.SimplicialComplex ℝ E)
    (hDspace : D.space = convexHull ℝ (V : Set E))
    (b : AffineBasis (Fin (d + 1)) ℝ E) (ρ : ℝ) (hρ : 0 < ρ) :
    0 < physicalInradius (similaritySeedInMacro D b ρ hρ.ne').space ∧
      physicalInradius (similaritySeedInMacro D b ρ hρ.ne').space =
        ρ * physicalInradius (convexHull ℝ (V : Set E)) ∧
      Metric.diam (similaritySeedInMacro D b ρ hρ.ne').space =
        ρ * Metric.diam (convexHull ℝ (V : Set E)) ∧
      Metric.diam (similaritySeedInMacro D b ρ hρ.ne').space /
        physicalInradius (similaritySeedInMacro D b ρ hρ.ne').space =
          Metric.diam (convexHull ℝ (V : Set E)) / physicalInradius (convexHull ℝ (V : Set E)) := by
  have hbounded : Bornology.IsBounded D.space := by
    rw [hDspace]
    exact (V.finite_toSet.isCompact_convexHull ℝ).isBounded
  have hinterior : (interior D.space).Nonempty := by
    rw [hDspace]
    exact ⟨0, h0⟩
  have hne := hinterior.mono interior_subset
  have hpos := physicalInradius_pos_of_nonempty_interior hbounded hinterior
  have hshape := similaritySeedInMacro_physical_shape D b hne hbounded hpos ρ hρ
  refine ⟨hshape.1, ?_, ?_, ?_⟩
  · simpa only [← hDspace] using similaritySeedInMacro_physicalInradius D b hne hbounded ρ hρ
  · simpa only [← hDspace] using similaritySeedInMacro_diam D b ρ hρ
  · simpa only [← hDspace] using hshape.2

end Collar

end
end RitzMain.Geometry
