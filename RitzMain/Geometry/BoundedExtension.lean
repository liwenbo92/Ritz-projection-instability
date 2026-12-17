import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

set_option autoImplicit false
open scoped NNReal
open Set Metric Function Module

namespace RitzMain.Geometry

section Coordinates
variable {ι : Type*} [Fintype ι]

def clipCoordinates (R : ℝ≥0) (v : ι → ℝ) : ι → ℝ :=
  fun i => max (-(R : ℝ)) (min (R : ℝ) (v i))

theorem clipCoordinates_norm_le (R : ℝ≥0) (v : ι → ℝ) :
    ‖clipCoordinates R v‖ ≤ (R : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg R.coe_nonneg).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith [R.coe_nonneg]) (min_le_left _ _)

theorem clipCoordinates_eq_self (R : ℝ≥0) {v : ι → ℝ} (hv : ‖v‖ ≤ (R : ℝ)) :
    clipCoordinates R v = v := by
  funext i
  have hi : |v i| ≤ (R : ℝ) := (norm_le_pi_norm v i).trans hv
  change max (-(R : ℝ)) (min (R : ℝ) (v i)) = v i
  rw [min_eq_right (abs_le.mp hi).2, max_eq_right (abs_le.mp hi).1]

theorem clipCoordinates_lipschitz (R : ℝ≥0) : LipschitzWith 1 (clipCoordinates (ι := ι) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro v w
  apply (dist_pi_le_iff (by positivity : 0 ≤ (1 : ℝ≥0) * dist v w)).mpr
  intro i
  simpa only [clipCoordinates, min_comm, Function.eval] using
    (((LipschitzWith.eval i).min_const (R : ℝ)).const_max (-(R : ℝ))).dist_le_mul v w

end Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Simultaneous extension with norm and Lipschitz control. The one constant is
fixed by the finite-dimensional normed space, before the set, map and bounds. -/
theorem exists_bounded_lipschitz_extension_constant :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (s : Set E) (g : E → E) (k M : ℝ≥0),
      LipschitzOnWith k g s → (∀ x ∈ s, ‖g x‖ ≤ (M : ℝ)) →
      ∃ u : E → E, EqOn u g s ∧ LipschitzWith (C * k) u ∧
        (∀ x, ‖u x‖ ≤ ((C * M : ℝ≥0) : ℝ)) := by
  classical
  let ι := Basis.ofVectorSpaceIndex ℝ E
  let A := (Basis.ofVectorSpace ℝ E).equivFun.toContinuousLinearEquiv
  let Ca := ‖A.toContinuousLinearMap‖₊
  let Cb := ‖A.symm.toContinuousLinearMap‖₊
  let C := max (Cb * Ca) 1
  refine ⟨C, lt_of_lt_of_le (by norm_num : (0 : ℝ≥0) < 1) (le_max_right _ _), ?_⟩
  intro s g k M hg hM
  have hA : LipschitzOnWith (Ca * k) (A ∘ g) s := A.lipschitz.comp_lipschitzOnWith hg
  obtain ⟨v, hv, hvs⟩ := hA.extend_pi
  let R : ℝ≥0 := Ca * M
  let u : E → E := A.symm ∘ clipCoordinates R ∘ v
  have hu : LipschitzWith (Cb * (Ca * k)) u := by
    simpa only [one_mul, Function.comp_assoc] using
      A.symm.lipschitz.comp ((clipCoordinates_lipschitz R).comp hv)
  have hnorm (x : E) : ‖u x‖ ≤ ((Cb * Ca * M : ℝ≥0) : ℝ) := by
    calc
      ‖u x‖ ≤ (Cb : ℝ) * ‖clipCoordinates R (v x)‖ := A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ (Cb : ℝ) * (R : ℝ) :=
        mul_le_mul_of_nonneg_left (clipCoordinates_norm_le R (v x)) Cb.coe_nonneg
      _ = ((Cb * Ca * M : ℝ≥0) : ℝ) := by simp only [R, NNReal.coe_mul]; ring
  refine ⟨u, ?_, ?_, ?_⟩
  · intro x hx
    have hAx : ‖A (g x)‖ ≤ (R : ℝ) := by
      exact (A.toContinuousLinearMap.le_opNorm (g x)).trans
        (mul_le_mul_of_nonneg_left (hM x hx) Ca.coe_nonneg)
    simp only [u, Function.comp_apply, ← hvs hx, clipCoordinates_eq_self R hAx,
      A.symm_apply_apply]
  · apply hu.weaken
    calc
      Cb * (Ca * k) = (Cb * Ca) * k := (mul_assoc _ _ _).symm
      _ ≤ C * k := mul_le_mul_right' (le_max_left _ _) _
  · intro x
    exact (hnorm x).trans (by exact_mod_cast mul_le_mul_right' (le_max_left (Cb * Ca) 1) M)

/-- A fixed-width radial cutoff; its Lipschitz constant is one at every radius. -/
def radialCutoff (R : ℝ) (x : E) : ℝ := min 1 (max 0 (R + 1 - ‖x‖))

theorem radialCutoff_bounds (R : ℝ) (x : E) :
    0 ≤ radialCutoff R x ∧ radialCutoff R x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem radialCutoff_eq_one (R : ℝ) {x : E} (hx : ‖x‖ ≤ R) : radialCutoff R x = 1 := by
  apply min_eq_left
  exact (by linarith : (1 : ℝ) ≤ R + 1 - ‖x‖).trans (le_max_right _ _)

theorem radialCutoff_lipschitz (R : ℝ) : LipschitzWith 1 (radialCutoff (E := E) R) := by
  have hnorm : LipschitzWith 1 (norm : E → ℝ) := lipschitzWith_one_norm
  have hinner : LipschitzWith 1 (fun x : E => R + 1 - ‖x‖) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, show R + 1 - ‖x‖ - (R + 1 - ‖y‖) = -(‖x‖ - ‖y‖) by ring, abs_neg]
    exact hnorm.dist_le_mul x y
  exact (hinner.const_max 0).const_min 1

theorem radialCutoff_hasCompactSupport (R : ℝ) : HasCompactSupport (radialCutoff (E := E) R) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (R + 1)) ?_
  intro x hx
  have hx' : R + 1 < ‖x‖ := by
    simpa only [mem_closedBall, dist_zero_right, not_le] using hx
  simp only [radialCutoff, max_eq_left (by linarith : R + 1 - ‖x‖ ≤ 0),
    min_eq_right zero_le_one]

theorem radialCutoff_tsupport_subset (R : ℝ) :
    tsupport (radialCutoff (E := E) R) ⊆ closedBall (0 : E) (R + 1) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  by_contra hxball
  have hx' : R + 1 < ‖x‖ := by
    simpa only [mem_closedBall, dist_zero_right, not_le] using hxball
  apply hx
  simp only [radialCutoff, max_eq_left (by linarith : R + 1 - ‖x‖ ≤ 0),
    min_eq_right zero_le_one]

/-- A bounded-set error has a compactly supported ambient extension. The constant
is fixed before the set, map and bounds. A common support radius is chosen from
the set before all maps and bounds, as needed for a family of interpolation errors. -/
theorem exists_uniform_compact_lipschitz_extension_constant :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (s : Set E), Bornology.IsBounded s →
      ∃ R : ℝ, 0 < R ∧ ∀ (g : E → E) (k M : ℝ≥0),
        LipschitzOnWith k g s → (∀ x ∈ s, ‖g x‖ ≤ (M : ℝ)) →
        ∃ e : E → E, EqOn e g s ∧ (∀ x, ‖e x‖ ≤ ((C * M : ℝ≥0) : ℝ)) ∧
          LipschitzWith (C * (k + M)) e ∧ HasCompactSupport e ∧
          tsupport e ⊆ closedBall (0 : E) (R + 1) := by
  obtain ⟨C, hC, hCext⟩ := exists_bounded_lipschitz_extension_constant (E := E)
  refine ⟨C, hC, ?_⟩
  intro s hs
  obtain ⟨R, hR, hRs⟩ := hs.exists_pos_norm_le
  refine ⟨R, hR, ?_⟩
  intro g k M hg hM
  obtain ⟨u, hug, hu, hnu⟩ := hCext s g k M hg hM
  let χ := radialCutoff (E := E) R
  let e : E → E := fun x => χ x • u x
  have hχ (x : E) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (radialCutoff_bounds R x).1]
    exact (radialCutoff_bounds R x).2
  have hχlip : LipschitzWith 1 χ := radialCutoff_lipschitz R
  refine ⟨e, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change χ x • u x = g x
    rw [show χ x = 1 from radialCutoff_eq_one R (hRs x hx), one_smul]
    exact hug hx
  · intro x
    rw [show e x = χ x • u x from rfl, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ x)).trans (hnu x)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    have hdiff : e x - e y = χ x • (u x - u y) + (χ x - χ y) • u y := by
      dsimp only [e]
      module
    have hfirst : |χ x| * ‖u x - u y‖ ≤ ((C * k : ℝ≥0) : ℝ) * dist x y :=
      (mul_le_of_le_one_left (norm_nonneg _) (hχ x)).trans (by
        simpa only [dist_eq_norm] using hu.dist_le_mul x y)
    have hsecond : |χ x - χ y| * ‖u y‖ ≤ dist x y * ((C * M : ℝ≥0) : ℝ) := by
      have hcxy : |χ x - χ y| ≤ dist x y := by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hχlip.dist_le_mul x y
      exact (mul_le_mul_of_nonneg_right hcxy (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (hnu y) dist_nonneg)
    calc
      ‖e x - e y‖ ≤ |χ x| * ‖u x - u y‖ + |χ x - χ y| * ‖u y‖ := by
        rw [hdiff]
        simpa only [norm_smul, Real.norm_eq_abs] using
          norm_add_le (χ x • (u x - u y)) ((χ x - χ y) • u y)
      _ ≤ ((C * k : ℝ≥0) : ℝ) * dist x y + dist x y * ((C * M : ℝ≥0) : ℝ) :=
        add_le_add hfirst hsecond
      _ = ((C * (k + M) : ℝ≥0) : ℝ) * dist x y := by
        simp only [NNReal.coe_mul, NNReal.coe_add]
        ring
  · exact (radialCutoff_hasCompactSupport R).smul_right
  · exact (tsupport_smul_subset_left χ u).trans (radialCutoff_tsupport_subset R)

/-- Single-map version of the uniform-support family theorem. -/
theorem exists_compact_lipschitz_extension_constant :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (s : Set E), Bornology.IsBounded s →
      ∀ (g : E → E) (k M : ℝ≥0),
        LipschitzOnWith k g s → (∀ x ∈ s, ‖g x‖ ≤ (M : ℝ)) →
        ∃ e : E → E, EqOn e g s ∧ (∀ x, ‖e x‖ ≤ ((C * M : ℝ≥0) : ℝ)) ∧
          LipschitzWith (C * (k + M)) e ∧ HasCompactSupport e := by
  obtain ⟨C, hC, hext⟩ := exists_uniform_compact_lipschitz_extension_constant (E := E)
  refine ⟨C, hC, ?_⟩
  intro s hs g k M hg hM
  obtain ⟨R, _hR, hRext⟩ := hext s hs
  obtain ⟨e, heg, hn, hl, hc, _hsupp⟩ := hRext g k M hg hM
  exact ⟨e, heg, hn, hl, hc⟩

end RitzMain.Geometry
