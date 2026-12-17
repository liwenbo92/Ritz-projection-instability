import RitzPk.Completion.Core.PolynomialLevelSelection
import RitzPk.Completion.Geometry.PersistentFrozenClocks
import RitzPk.Completion.Inputs.CatalogueRetainedRows

/-!
# A strict power clock on every birth of a selected row

For P = 2^(row+1), the address at depth j+1 is 2P(j+1) - P.
Choose P large enough to pay the initial and slope costs together.
The birth estimate uses P(j+1) as a lower bound. The affine upper
bound is used only to control linear growth of the fine levels.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open AvailableScales RitzMain.Analysis.ScaleSelection Filter Inputs
open scoped Topology

structure DirectLevels (q : ℕ) (ω : ℝ → ℝ) (start gap row : ℕ) (ρ ν : ℝ) where
  W : Levels q (polynomialInterpolationError q ω) start gap
  exactLevel : ∀ j, W.m j = siblingLevel row j
  strongBirth : ∀ j, dyadic (W.r j) ≤ dyadic (W.m j)*ρ^(j+1)
  firstGap : gap ≤ W.m 0
  strictPower : ∃ p : ℝ, 1 < p ∧ p < ν ∧ W.r = shifted p 0 ∘ W.m

private theorem direct_row_size (i : ℕ) : i ≤ 2^(i+1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have h : 0 < 2^(i+1) := by positivity
    rw [pow_succ _ (i+1)]
    omega

variable {q : ℕ} {ω : ℝ → ℝ} {A ρ ν : ℝ}

set_option maxHeartbeats 1200000 in
theorem direct_power_levels (s : ℕ) (K : UniversalPolynomialClock q ω 1)
    (hw : SubpowerModulus ω) (hA : 0 < A) (hρ : 0 < ρ) (hν : 1 < ν)
    (start gap : ℕ) :
    ∃ t : ℕ, ∃ L : DirectLevels q ω start gap (retainedRow (fun _ => 0) s t) ρ ν,
      ∀ J, A * dyadic (L.W.m J)^ν ≤ dyadic (L.W.r J) := by
  obtain ⟨p,hp,hpν⟩ := exists_between hν
  let ε := (p-1)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hp)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (K.eventual_affine_upper he)
  obtain ⟨M,hM,_,hstep⟩ := choose_step (sub_pos.mpr hp) (-log₂ ρ) gap
  obtain ⟨N,hN,hN1,hoff⟩ :=
    choose_step (sub_pos.mpr hpν) (log₂ (A*1^ν/1)+1) (M+start+T)
  obtain ⟨t,ht⟩ := retainedRow_unbounded (fun _ => 0) s N
  let row := retainedRow (fun _ => 0) s t
  let P : ℕ := 2^(row+1)
  have hNP : N ≤ P := ht.trans (direct_row_size row)
  have hMP : M ≤ P := (show M ≤ N by omega).trans hNP
  have hg := hM.trans hMP
  have hbirth : -log₂ ρ ≤ (p-1)*(P:ℝ) :=
    hstep.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hMP) (sub_nonneg.mpr hp.le))
  let m := siblingLevel row
  let r := shifted p 0 ∘ m
  have lower (i : ℕ) : P*(i+1) ≤ m i := (siblingLevel_bounds row i).1
  have hlevel (i : ℕ) : N ≤ m i := by
    have hl := lower i
    rw [Nat.mul_succ] at hl
    omega
  have hex (i : ℕ) : 0 ≤ (p-1)*(m i:ℝ) :=
    mul_nonneg (sub_nonneg.mpr hp.le) (Nat.cast_nonneg _)
  have hi (i : ℕ) : m (i+1) = m i + 2*P := by
    dsimp only [m,siblingLevel,P]
    ring
  let W : Levels q (polynomialInterpolationError q ω) start gap := {
    m := m
    r := r
    ready := (show start ≤ N by omega).trans (hlevel 0)
    before := fun i => shifted_finer (hex i)
    step := by intro i; rw [hi]; omega
    dominates := by
      intro i
      have hle : m i ≤ m (i+1) := by rw [hi]; omega
      have h : r i + (m (i+1)-m i) ≤ r (i+1) := shifted_gap hp.le (hex i) hle
      omega
    linear := by
      apply affine_bound (f := r) (N := 0) (M := 2^(row+2)) (c := p) (zero_lt_one.trans hp).le
      intro i
      have hle : m i ≤ coarse 0 (2^(row+2)) i := by
        rw [coarse,zero_add]
        exact (siblingLevel_bounds row i).2.le
      have hmul := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hle : (m i : ℝ) ≤ coarse 0 (2^(row+2)) i) (zero_lt_one.trans hp).le
      change (shifted p 0 (m i) : ℝ) ≤ _
      linarith only [hmul,shifted_upper (hex i)]
    interpolation := by
      intro i
      have hone : (1:ℝ) ≤ m i := by exact_mod_cast hN1.trans (hlevel i)
      have hh := hT (m i) ((show T ≤ N by omega).trans (hlevel i))
      have hsmall : ε ≤ ε*(m i:ℝ) := le_mul_of_one_le_right he.le hone
      have hle : K.level (m i) ≤ shifted p 0 (m i) := by
        apply (Nat.cast_le (α := ℝ)).mp
        dsimp [ε] at hh hsmall
        linarith only [hh,hsmall,shifted_lower p 0 (m i)]
      change polynomialInterpolationError q ω (dyadic (shifted p 0 (m i))) ≤ _
      simpa only [unit_scale] using K.errorBudget_of_level_le hw zero_lt_one (m i) _ hle }
  have hb (i : ℕ) : dyadic (r i) ≤ dyadic (m i)*ρ^(i+1) := by
    have hl : (P:ℝ) * ((i+1 : ℕ):ℝ) ≤ (m i:ℝ) := by exact_mod_cast lower i
    have h : -log₂ ρ * ((i+1 : ℕ):ℝ) ≤ (r i:ℝ)-(m i:ℝ) := by
      change _ ≤ (shifted p 0 (m i):ℝ)-(m i:ℝ)
      linarith only [shifted_lower p 0 (m i),
        mul_le_mul_of_nonneg_right hbirth (Nat.cast_nonneg (i+1)),
        mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp.le)]
    simpa only [unit_scale] using creation_of_excess (a := 1) zero_lt_one hρ h
  have hfirst : gap ≤ m 0 := hg.trans (by simpa only [zero_add,mul_one] using lower 0)
  refine ⟨t,⟨W,fun _ => rfl,hb,hfirst,⟨p,hp,hpν,rfl⟩⟩,?_⟩
  intro i
  have hpay : log₂ (A*1^ν/1)+(r i:ℝ) ≤ ν*(m i:ℝ) := by
    change _ + (shifted p 0 (m i):ℝ) ≤ _
    linarith only [hoff,shifted_upper (hex i),mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hlevel i) : (N:ℝ) ≤ m i) (sub_nonneg.mpr hpν.le)]
  change A * dyadic (m i)^ν ≤ dyadic (r i)
  simpa only [unit_scale] using grading_of_bare_exponents (a := 1) zero_lt_one hA hpay

end RitzPk.Completion.Public.PolynomialHistory.Twin
