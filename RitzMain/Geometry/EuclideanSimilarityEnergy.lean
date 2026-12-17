import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-!
Actual Lebesgue cell integrals under positive Euclidean similarities.

Volume is the canonical Lebesgue measure of EuclideanSpace. Constant-gradient
cell energy below is a literal Bochner set integral of the real Euclidean
inner product. Haar volume scaling and the two inverse gradient factors give
the physical natural power rho^(d-2). The public cell statements retain
measurability, finite volume and actual integrability; finite vertex hulls
supply those guards by compactness, including empty and null-volume hulls.

This is an intermediate constant-gradient cell identity. It neither identifies
the weak gradient of a transported function nor constructs Sobolev, conforming
P1, Ritz, or instability statements.
-/

set_option autoImplicit false
open Set MeasureTheory
open scoped Pointwise ENNReal

namespace RitzMain.Geometry
noncomputable section

variable {d : ℕ}

theorem euclideanSimilarity_image_eq_translate_smul
    (S : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) :
    (fun x => c + ρ • x) '' S = (fun x => c + x) '' (ρ • S) := by
  change (fun x => c + ρ • x) '' S =
    (fun x => c + x) '' ((fun x : EuclideanSpace ℝ (Fin d) => ρ • x) '' S)
  rw [Set.image_image]

theorem euclideanSimilarity_measurableSet
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (c : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (hρ : 0 < ρ) :
    MeasurableSet ((fun x => c + ρ • x) '' S) := by
  rw [euclideanSimilarity_image_eq_translate_smul]
  exact (Homeomorph.addLeft c).toMeasurableEquiv.measurableSet_image.mpr
    (hS.const_smul_of_ne_zero hρ.ne')

/-- Exact extended-real Lebesgue volume scaling, before taking real values. -/
theorem euclideanSimilarity_volume
    (S : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) (hρ : 0 < ρ) :
    volume ((fun x => c + ρ • x) '' S) = ENNReal.ofReal (ρ ^ d) * volume S := by
  rw [euclideanSimilarity_image_eq_translate_smul, Set.image_add_left, measure_preimage_add]
  simpa only [finrank_euclideanSpace_fin] using
    Measure.addHaar_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin d))) hρ.le S

theorem euclideanSimilarity_volume_real
    (S : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) (hρ : 0 < ρ) :
    volume.real ((fun x => c + ρ • x) '' S) = ρ ^ d * volume.real S := by
  simp only [MeasureTheory.measureReal_def, euclideanSimilarity_volume S c ρ hρ,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ.le d)]

theorem euclideanSimilarity_volume_ne_top
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSfinite : volume S ≠ ∞)
    (c : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (hρ : 0 < ρ) :
    volume ((fun x => c + ρ • x) '' S) ≠ ∞ := by
  rw [euclideanSimilarity_volume S c ρ hρ]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSfinite

/-- Null cells remain null, while a positive scale introduces no new null cells. -/
theorem euclideanSimilarity_volume_zero_iff
    (S : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) (hρ : 0 < ρ) :
    volume ((fun x => c + ρ • x) '' S) = 0 ↔ volume S = 0 := by
  have hfactor : ENNReal.ofReal (ρ ^ d) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hρ d)
  rw [euclideanSimilarity_volume S c ρ hρ, mul_eq_zero]
  simp only [hfactor, false_or]

theorem euclideanSimilarity_inv_smul_inner
    (ρ : ℝ) (g h : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (ρ⁻¹ • g) (ρ⁻¹ • h) = (ρ⁻¹ * ρ⁻¹) * inner ℝ g h := by
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- This is the literal physical natural power, with the dimension guard
needed to replace d by (d-2)+2. -/
theorem euclideanSimilarity_energy_power (hd : 2 ≤ d) (ρ : ℝ) (hρ : 0 < ρ) :
    ρ ^ d * (ρ⁻¹ * ρ⁻¹) = ρ ^ (d - 2) := by
  calc
    ρ ^ d * (ρ⁻¹ * ρ⁻¹) = (ρ ^ (d - 2) * ρ ^ 2) * (ρ⁻¹ * ρ⁻¹) := by
      rw [← pow_add, Nat.sub_add_cancel hd]
    _ = ρ ^ (d - 2) := by
      field_simp [hρ.ne']

private theorem euclideanSimilarity_constant_integral_algebra (hd : 2 ≤ d)
    (S : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) (hρ : 0 < ρ) (g h : EuclideanSpace ℝ (Fin d)) :
    (∫ _x in (fun x => c + ρ • x) '' S, inner ℝ (ρ⁻¹ • g) (ρ⁻¹ • h)) =
      ρ ^ (d - 2) * (∫ _x in S, inner ℝ g h) := by
  simp only [MeasureTheory.setIntegral_const, smul_eq_mul]
  rw [euclideanSimilarity_volume_real S c ρ hρ, euclideanSimilarity_inv_smul_inner]
  calc
    (ρ ^ d * volume.real S) * ((ρ⁻¹ * ρ⁻¹) * inner ℝ g h) =
        (ρ ^ d * (ρ⁻¹ * ρ⁻¹)) * (volume.real S * inner ℝ g h) := by ring
    _ = ρ ^ (d - 2) * (volume.real S * inner ℝ g h) := by
      rw [euclideanSimilarity_energy_power hd ρ hρ]

/-- The actual constant-gradient cell integral, together with measurable,
finite-volume and integrability guards on both sides. -/
theorem euclideanSimilarity_cell_energy_with_guards (hd : 2 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hSfinite : volume S ≠ ∞)
    (c : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (hρ : 0 < ρ)
    (g h : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet ((fun x => c + ρ • x) '' S) ∧
      volume ((fun x => c + ρ • x) '' S) ≠ ∞ ∧
      IntegrableOn (fun _x => inner ℝ g h) S volume ∧
      IntegrableOn (fun _x => inner ℝ (ρ⁻¹ • g) (ρ⁻¹ • h))
        ((fun x => c + ρ • x) '' S) volume ∧
      (∫ _x in (fun x => c + ρ • x) '' S, inner ℝ (ρ⁻¹ • g) (ρ⁻¹ • h)) =
        ρ ^ (d - 2) * (∫ _x in S, inner ℝ g h) := by
  have himagefinite := euclideanSimilarity_volume_ne_top hSfinite c ρ hρ
  exact ⟨euclideanSimilarity_measurableSet hS c ρ hρ, himagefinite,
    integrableOn_const hSfinite, integrableOn_const himagefinite,
    euclideanSimilarity_constant_integral_algebra hd S c ρ hρ g h⟩

theorem euclideanSimilarity_cell_energy (hd : 2 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hSfinite : volume S ≠ ∞)
    (c : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (hρ : 0 < ρ)
    (g h : EuclideanSpace ℝ (Fin d)) :
    (∫ _x in (fun x => c + ρ • x) '' S, inner ℝ (ρ⁻¹ • g) (ρ⁻¹ • h)) =
      ρ ^ (d - 2) * (∫ _x in S, inner ℝ g h) :=
  (euclideanSimilarity_cell_energy_with_guards hd hS hSfinite c ρ hρ g h).2.2.2.2

theorem euclideanSimilarity_bounded_cell_energy (hd : 2 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hbounded : Bornology.IsBounded S)
    (c : EuclideanSpace ℝ (Fin d)) (ρ : ℝ) (hρ : 0 < ρ)
    (g h : EuclideanSpace ℝ (Fin d)) :
    (∫ _x in (fun x => c + ρ • x) '' S, inner ℝ (ρ⁻¹ • g) (ρ⁻¹ • h)) =
      ρ ^ (d - 2) * (∫ _x in S, inner ℝ g h) :=
  euclideanSimilarity_cell_energy hd hS hbounded.measure_lt_top.ne c ρ hρ g h

/-- Finite hull compactness discharges every measurability and finite-volume
guard; no cell-volume or energy-scaling premise is supplied. -/
theorem euclideanSimilarity_finite_hull_cell_energy_with_guards (hd : 2 ≤ d)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) (hρ : 0 < ρ) (g h : EuclideanSpace ℝ (Fin d)) :
    MeasurableSet ((fun x => c + ρ • x) '' convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) ∧
      volume ((fun x => c + ρ • x) '' convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) ≠ ∞ ∧
      IntegrableOn (fun _x => inner ℝ g h) (convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) volume ∧
      IntegrableOn (fun _x => inner ℝ (ρ⁻¹ • g) (ρ⁻¹ • h))
        ((fun x => c + ρ • x) '' convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d)))) volume ∧
      (∫ _x in (fun x => c + ρ • x) '' convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))),
          inner ℝ (ρ⁻¹ • g) (ρ⁻¹ • h)) =
        ρ ^ (d - 2) * (∫ _x in convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))), inner ℝ g h) := by
  have hcompact := V.finite_toSet.isCompact_convexHull ℝ
  exact euclideanSimilarity_cell_energy_with_guards hd hcompact.isClosed.measurableSet
    hcompact.measure_ne_top c ρ hρ g h

theorem euclideanSimilarity_finite_hull_cell_energy (hd : 2 ≤ d)
    (V : Finset (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d))
    (ρ : ℝ) (hρ : 0 < ρ) (g h : EuclideanSpace ℝ (Fin d)) :
    (∫ _x in (fun x => c + ρ • x) '' convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))),
        inner ℝ (ρ⁻¹ • g) (ρ⁻¹ • h)) =
      ρ ^ (d - 2) * (∫ _x in convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin d))), inner ℝ g h) :=
  (euclideanSimilarity_finite_hull_cell_energy_with_guards hd V c ρ hρ g h).2.2.2.2

end
end RitzMain.Geometry
