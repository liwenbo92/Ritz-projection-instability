import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic

/-!
Outward coorientation from actual local scalar defining functions.

The hypotheses concern genuine derivatives and a local inclusion of negative
sublevel sets. No normal-field, triangulation, or meshing theorem is assumed.
Fréchet differentiability at the common zero suffices; continuity of the
derivative on a neighborhood is not needed for this uniqueness statement.
-/

set_option autoImplicit false
open Set Filter Topology

namespace RitzMain.Geometry

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonzero real linear functional which is nonpositive on the negative
halfspace of another is a positive scalar multiple of it. -/
theorem positive_multiple_of_negative_halfspace {L M : E →L[ℝ] ℝ}
    (hL : L ≠ 0) (hM : M ≠ 0)
    (hsign : ∀ v : E, L v < 0 → M v ≤ 0) :
    ∃ a : ℝ, 0 < a ∧ M = a • L := by
  have hval : ∃ v : E, L v ≠ 0 := by
    by_contra h
    apply hL
    ext v
    change L v = 0
    by_contra hv
    exact h ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hval
  let u : E := (L v)⁻¹ • v
  have hLu : L u = 1 := by simp [u, hv]
  have hker (w : E) (hLw : L w = 0) : M w = 0 := by
    by_contra hMw
    let y : E := -u + ((M u + 1) / M w) • w
    have hLy : L y < 0 := by simp [y, hLu, hLw]
    have hMy : M y = 1 := by
      simp only [y, map_add, map_neg, map_smul, smul_eq_mul]
      rw [div_mul_cancel₀ _ hMw]
      ring
    have hbad := hsign y hLy
    linarith
  have hMu_nonneg : 0 ≤ M u := by
    have h := hsign (-u) (by simp [hLu])
    simpa only [map_neg, neg_nonpos] using h
  have hmul : M = (M u) • L := by
    ext w
    have h0 : L (w - (L w) • u) = 0 := by simp [hLu]
    have hMw := hker (w - (L w) • u) h0
    simp only [map_sub, map_smul, smul_eq_mul] at hMw
    change M w = M u * L w
    exact (sub_eq_zero.mp hMw).trans (mul_comm _ _)
  have hMu_ne : M u ≠ 0 := by
    intro hz
    apply hM
    simpa only [hz, zero_smul] using hmul
  exact ⟨M u, lt_of_le_of_ne hMu_nonneg (Ne.symm hMu_ne), hmul⟩

/-- The actual one-sided directional slope limit obtained by composing the
Fréchet derivative with the affine ray. -/
theorem directional_slope_tendsto {f : E → ℝ} {L : E →L[ℝ] ℝ} {z : E}
    (hf : HasFDerivAt f L z) (v : E) :
    Tendsto (fun t : ℝ => t⁻¹ * (f (z + t • v) - f z)) (𝓝[>] 0) (𝓝 (L v)) := by
  have hray : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa only [one_smul, id_eq] using! ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hcomp : HasDerivAt (fun t : ℝ => f (z + t • v)) (L v) 0 := by
    simpa only [Function.comp_def] using! hf.comp_hasDerivAt_of_eq 0 hray (by simp)
  simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using
    hcomp.tendsto_slope_zero_right

/-- Local inclusion of the same negative side fixes the derivative coorientation.
Nonzero derivatives and common zero values are explicit; no boundary oracle is
an ordinary argument. -/
theorem positive_multiple_of_local_sublevel
    {f g : E → ℝ} {L M : E →L[ℝ] ℝ} {z : E}
    (hf : HasFDerivAt f L z) (hg : HasFDerivAt g M z)
    (hfz : f z = 0) (hgz : g z = 0) (hL : L ≠ 0) (hM : M ≠ 0)
    (hsub : ∀ᶠ y in 𝓝 z, f y < 0 → g y < 0) :
    ∃ a : ℝ, 0 < a ∧ M = a • L := by
  apply positive_multiple_of_negative_halfspace hL hM
  intro v hLv
  by_contra hMv
  have hMvpos : 0 < M v := lt_of_not_ge hMv
  have hflim := directional_slope_tendsto hf v
  have hglim := directional_slope_tendsto hg v
  have hfneg : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * f (z + t • v) < 0 := by
    simpa only [hfz, sub_zero] using hflim.eventually (Iio_mem_nhds hLv)
  have hgpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t⁻¹ * g (z + t • v) := by
    simpa only [hgz, sub_zero] using hglim.eventually (Ioi_mem_nhds hMvpos)
  have hpath : Tendsto (fun t : ℝ => z + t • v) (𝓝[>] 0) (𝓝 z) := by
    have hc : ContinuousAt (fun t : ℝ => z + t • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa only [zero_smul, add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsubray : ∀ᶠ t : ℝ in 𝓝[>] 0, f (z + t • v) < 0 → g (z + t • v) < 0 :=
    hpath.eventually hsub
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hft, hgt, hst, ht⟩ := (hfneg.and (hgpos.and (hsubray.and htpos))).exists
  have hfin : f (z + t • v) < 0 := by
    by_contra hnot
    have hnonneg : 0 ≤ t⁻¹ * f (z + t • v) :=
      mul_nonneg (inv_pos.mpr ht).le (le_of_not_gt hnot)
    exact (not_lt_of_ge hnonneg) hft
  have hgin : g (z + t • v) < 0 := hst hfin
  have hnonpos : t⁻¹ * g (z + t • v) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr ht).le hgin.le
  exact (not_lt_of_ge hnonpos) hgt

end Normed

section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Explicit represented gradients for the same local negative side have the
same normalized direction. This does not construct a normal field. -/
theorem normalized_gradient_eq_of_local_sublevel
    {f g : E → ℝ} {z a b : E}
    (hf : HasFDerivAt f (innerSL ℝ a) z) (hg : HasFDerivAt g (innerSL ℝ b) z)
    (hfz : f z = 0) (hgz : g z = 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hsub : ∀ᶠ y in 𝓝 z, f y < 0 → g y < 0) :
    NormedSpace.normalize a = NormedSpace.normalize b := by
  have hLa : innerSL ℝ a ≠ 0 := by
    intro h
    apply ha
    apply (innerSL_inj (𝕜 := ℝ)).mp
    simpa only [map_zero] using h
  have hLb : innerSL ℝ b ≠ 0 := by
    intro h
    apply hb
    apply (innerSL_inj (𝕜 := ℝ)).mp
    simpa only [map_zero] using h
  obtain ⟨c, hc, hmul⟩ := positive_multiple_of_local_sublevel hf hg hfz hgz hLa hLb hsub
  have hba : b = c • a := by
    apply (innerSL_inj (𝕜 := ℝ)).mp
    calc
      innerSL ℝ b = c • innerSL ℝ a := hmul
      _ = innerSL ℝ (c • a) := by
        ext w
        change c * inner ℝ a w = inner ℝ (c • a) w
        simp [inner_smul_left]
  rw [hba, NormedSpace.normalize_smul_of_pos hc]

end InnerProduct
end RitzMain.Geometry
