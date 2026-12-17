import RitzPk.PolynomialSeries

/-! # Derivative bases on linear and nonuniform schedules

An upper affine envelope suffices. In the arithmetic case one takes the
actual offset and step of the same history. The only factor lost to the
offset is in the prefactor of the Lipschitz estimate.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.SuppliedNormalized
open RitzPk.Completion.Geometry.PersistentCommonInput
open PersistentReference PersistentFixed SeedGrid Set MeasureTheory Filter
open scoped Classical ENNReal Distributions Topology

variable {n q k s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {err : ℝ → ℝ} {W : Levels q err s g}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}
  {R : FixedRealization Ω} {seams : Set (E (n+1))} {G : PolynomialGeometryConstants}

namespace Packets
variable {Y : GeometricRun Ω A W} (P : Packets Y)

theorem affine_envelope (W : Levels q err s g) :
    ∃ N M : ℕ, ∀ j, W.m j ≤ coarse N M j := by
  obtain ⟨L,_,hL⟩ := W.linear
  refine ⟨0,⌈L⌉₊,fun j => (W.before j).trans ?_⟩
  simp only [coarse,zero_add]
  have h : (W.r j : ℝ) ≤ (⌈L⌉₊ : ℝ) * ((j : ℝ)+1) := by
    rw [add_comm (j : ℝ)]
    exact (hL j).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil L) (by positivity))
  exact_mod_cast h

theorem series_rates (hb : Bornology.IsBounded (B : Set (E (n+1))))
    (S : Ready H (Calibration.base H) s g)
    (sep : SeparatedHosts B A.support (body Y)) (hd3 : 3 ≤ n+1)
    (h : H.seed.SourceRate H.degreePositive H.catalogue)
    {N M : ℕ} (hclock : ∀ j, W.m j ≤ coarse N M j) :
    FamilyRates (P.series hb S sep hd3) (outerRate H M) hd := by
  apply fixedFamilyRates _ _ hd (outer_gt_one h M) (outer_gate h M)
  obtain ⟨L,hL,hLip⟩ := h.lip
  refine ⟨L * (2:ℝ)^N * A.η⁻¹, mul_pos (mul_pos hL (by positivity)) (inv_pos.mpr A.η_pos),?_⟩
  intro j x y
  change |(P.cert j).input x - (P.cert j).input y| ≤ _
  rw [P.formula,P.formula]
  refine (hLip (j+1) _ _).trans ?_
  rw [scale_difference (A.scale_pos (W.m j)),← mul_assoc,outerRate,← dilation_cost]
  have hp := A.scale_pos (coarse N M j)
  have ht := H.catalogue.ratio_pos
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) dist_nonneg
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le hp (mul_le_mul_of_nonneg_right
    (dyadic_le_of_le (hclock j)) A.η_pos.le)

end Packets
end RitzPk.Completion.Public.PolynomialHistory
