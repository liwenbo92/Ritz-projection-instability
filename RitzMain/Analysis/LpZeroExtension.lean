import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

/-!
Actual zero extension and restriction on L² equivalence classes.
The extension uses a measurable indicator, is linear and isometric, and
does not depend on the chosen representative of the restricted class.
No Sobolev membership or weak-gradient conclusion is assumed here.
-/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open MeasureTheory Set
open scoped ENNReal

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
  {μ : Measure α}

/-- The actual representative is extended by the indicator of the set. -/
def zeroExtendL2Fun (s : Set α) (hs : MeasurableSet s)
    (f : Lp F 2 (μ.restrict s)) : Lp F 2 μ :=
  ((memLp_indicator_iff_restrict hs).mpr (Lp.memLp f)).toLp (s.indicator f)

theorem zeroExtendL2Fun_coeFn (s : Set α) (hs : MeasurableSet s)
    (f : Lp F 2 (μ.restrict s)) :
    zeroExtendL2Fun s hs f =ᵐ[μ] s.indicator f :=
  MemLp.coeFn_toLp _

theorem zeroExtendL2Fun_norm (s : Set α) (hs : MeasurableSet s)
    (f : Lp F 2 (μ.restrict s)) : ‖zeroExtendL2Fun s hs f‖ = ‖f‖ := by
  rw [zeroExtendL2Fun, Lp.norm_toLp, Lp.norm_def,
    eLpNorm_indicator_eq_eLpNorm_restrict hs]

variable [NormedSpace ℝ F]

/-- Zero extension is a genuine linear isometry between the L² classes. -/
def zeroExtendL2 (s : Set α) (hs : MeasurableSet s) :
    Lp F 2 (μ.restrict s) →ₗᵢ[ℝ] Lp F 2 μ where
  toFun := zeroExtendL2Fun s hs
  map_add' f g := by
    apply Lp.ext
    have hadd := (ae_restrict_iff' hs).mp (Lp.coeFn_add f g)
    filter_upwards [zeroExtendL2Fun_coeFn s hs (f + g),
      Lp.coeFn_add (zeroExtendL2Fun s hs f) (zeroExtendL2Fun s hs g),
      zeroExtendL2Fun_coeFn s hs f, zeroExtendL2Fun_coeFn s hs g, hadd]
      with x hsum hright hf hg ha
    rw [hsum, hright, Pi.add_apply, hf, hg]
    by_cases hx : x ∈ s
    · simpa only [indicator_of_mem hx, Pi.add_apply] using ha hx
    · simp only [indicator_of_notMem hx, Pi.add_apply, zero_add]
  map_smul' c f := by
    apply Lp.ext
    have hsmul := (ae_restrict_iff' hs).mp (Lp.coeFn_smul c f)
    filter_upwards [zeroExtendL2Fun_coeFn s hs (c • f),
      Lp.coeFn_smul c (zeroExtendL2Fun s hs f), zeroExtendL2Fun_coeFn s hs f,
      hsmul] with x hc hr hf ha
    change zeroExtendL2Fun s hs (c • f) x = (c • zeroExtendL2Fun s hs f) x
    rw [hc, hr, Pi.smul_apply, hf]
    by_cases hx : x ∈ s
    · simpa only [indicator_of_mem hx, Pi.smul_apply, smul_eq_mul] using ha hx
    · simp only [indicator_of_notMem hx, Pi.smul_apply, smul_zero]
  norm_map' := zeroExtendL2Fun_norm s hs

theorem zeroExtendL2_coeFn (s : Set α) (hs : MeasurableSet s)
    (f : Lp F 2 (μ.restrict s)) : zeroExtendL2 s hs f =ᵐ[μ] s.indicator f :=
  zeroExtendL2Fun_coeFn s hs f

theorem zeroExtendL2_norm (s : Set α) (hs : MeasurableSet s)
    (f : Lp F 2 (μ.restrict s)) : ‖zeroExtendL2 s hs f‖ = ‖f‖ :=
  (zeroExtendL2 s hs).norm_map f

/-- The extension preserves every essential Lp seminorm, including p=∞,
without totalizing a possibly infinite seminorm through `toReal`. -/
theorem zeroExtendL2_eLpNorm (s : Set α) (hs : MeasurableSet s)
    (f : Lp F 2 (μ.restrict s)) (p : ℝ≥0∞) :
    eLpNorm (zeroExtendL2 s hs f) p μ = eLpNorm f p (μ.restrict s) := by
  rw [eLpNorm_congr_ae (zeroExtendL2_coeFn s hs f),
    eLpNorm_indicator_eq_eLpNorm_restrict hs]

/-- Finite essential-supremum norms are preserved as actual real norms. -/
theorem zeroExtendL2_essentialSup_norm (s : Set α) (hs : MeasurableSet s)
    (f : Lp F 2 (μ.restrict s)) (hf : eLpNorm f ∞ (μ.restrict s) ≠ ⊤) :
    eLpNorm (zeroExtendL2 s hs f) ∞ μ ≠ ⊤ ∧
      (eLpNorm (zeroExtendL2 s hs f) ∞ μ).toReal =
        (eLpNorm f ∞ (μ.restrict s)).toReal := by
  rw [zeroExtendL2_eLpNorm]
  exact ⟨hf, rfl⟩

/-- Restriction is the canonical bounded map induced by restricted measure. -/
def restrictL2 (s : Set α) : Lp F 2 μ →L[ℝ] Lp F 2 (μ.restrict s) :=
  Lp.LpToLpOfMeasureLeSMul (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
    (by simpa only [one_smul] using (Measure.restrict_le_self : μ.restrict s ≤ μ))

theorem restrictL2_coeFn (s : Set α) (f : Lp F 2 μ) :
    restrictL2 s f =ᵐ[μ.restrict s] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f

theorem restrictL2_zeroExtendL2 (s : Set α) (hs : MeasurableSet s)
    (f : Lp F 2 (μ.restrict s)) : restrictL2 s (zeroExtendL2 s hs f) = f := by
  apply Lp.ext
  filter_upwards [restrictL2_coeFn s (zeroExtendL2 s hs f),
    ae_restrict_of_ae (zeroExtendL2_coeFn s hs f), ae_restrict_mem hs]
    with x hr he hx
  rw [hr, he, indicator_of_mem hx]

theorem zeroExtendL2_zero_outside (s : Set α) (hs : MeasurableSet s)
    (f : Lp F 2 (μ.restrict s)) :
    ∀ᵐ x ∂μ, x ∉ s → zeroExtendL2 s hs f x = 0 := by
  filter_upwards [zeroExtendL2_coeFn s hs f] with x hx hxs
  rw [hx, indicator_of_notMem hxs]

theorem zeroExtendL2_restrictL2 (s : Set α) (hs : MeasurableSet s)
    (f : Lp F 2 μ) (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) :
    zeroExtendL2 s hs (restrictL2 s f) = f := by
  apply Lp.ext
  have hr := (ae_restrict_iff' hs).mp (restrictL2_coeFn s f)
  filter_upwards [zeroExtendL2_coeFn s hs (restrictL2 s f), hr, hf]
    with x he hr hf
  rw [he]
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx, hr hx]
  · rw [indicator_of_notMem hx, hf hx]

/-- Vanishing outside a measurable set is a closed condition on L² classes. -/
theorem isClosed_L2_zero_outside (s : Set α) (hs : MeasurableSet s) :
    IsClosed {f : Lp F 2 μ | ∀ᵐ x ∂μ, x ∉ s → f x = 0} := by
  have heq : {f : Lp F 2 μ | ∀ᵐ x ∂μ, x ∉ s → f x = 0} =
      {f : Lp F 2 μ | zeroExtendL2 s hs (restrictL2 s f) = f} := by
    ext f
    constructor
    · exact zeroExtendL2_restrictL2 s hs f
    · intro hf
      rw [← hf]
      exact zeroExtendL2_zero_outside s hs (restrictL2 s f)
  rw [heq]
  exact isClosed_eq ((zeroExtendL2 s hs).continuous.comp (restrictL2 s).continuous)
    continuous_id

/-- Literal ambient inner-product integrals of zero extensions equal the
restricted integrals. In Sobolev applications these are the gradient energies. -/
theorem zeroExtendL2_integral_inner {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] (s : Set α) (hs : MeasurableSet s)
    (f g : Lp G 2 (μ.restrict s)) :
    (∫ x, inner ℝ (zeroExtendL2 s hs f x) (zeroExtendL2 s hs g x) ∂μ) =
      ∫ x in s, inner ℝ (f x) (g x) ∂μ := by
  calc
    _ = ∫ x, s.indicator (fun y => inner ℝ (f y) (g y)) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [zeroExtendL2_coeFn s hs f, zeroExtendL2_coeFn s hs g]
        with x hf hg
      rw [hf, hg]
      by_cases hx : x ∈ s <;> simp only [indicator_of_mem, indicator_of_notMem, hx,
        not_false_eq_true, inner_zero_left]
    _ = _ := integral_indicator hs

end RitzMain.Analysis.Sobolev
