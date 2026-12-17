import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open Set
open scoped Classical

def favorableLevel (ω : ℝ → ℝ) (ε : ℝ) (r : ℕ) : Prop :=
  ω ((2 : ℝ)^(-(r : ℝ))) ≤ (2 : ℝ)^(-((1-ε)*(r : ℝ)))

def FavorableLowerDensity (ω : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
    c*(R : ℝ) ≤ ((Finset.Icc 1 R).filter (fun r => favorableLevel ω ε r)).card

def FavorablePowerWindows (ω : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 < A ∧ ∃ N : ℕ, ∀ R : ℕ, N ≤ R →
    ∃ r : ℕ, R ≤ r ∧ (r : ℝ) ≤ A*(R : ℝ) ∧ favorableLevel ω ε r

/-- A favorable level for a stronger exponent is also favorable for a
weaker exponent, including exponents greater than or equal to one. -/
theorem favorableLevel_mono_exponent {ω : ℝ → ℝ} {ε η : ℝ} {r : ℕ}
    (hεη : ε ≤ η) (h : favorableLevel ω ε r) : favorableLevel ω η r := by
  unfold favorableLevel at h ⊢
  apply h.trans
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  nlinarith

/-- A good epsilon/2 level fills an entire forward interval for epsilon.
The shorter factor 1+epsilon/2 avoids division by 1-epsilon. -/
theorem favorableLevel_of_forward_interval {ω : ℝ → ℝ}
    (hmono : MonotoneOn ω (Ici 0)) {ε : ℝ} (hε : 0 < ε) (hεhalf : ε ≤ 1/2)
    {r s : ℕ} (hrs : r ≤ s) (hs : (s : ℝ) ≤ (1+ε/2)*(r : ℝ))
    (hr : favorableLevel ω (ε/2) r) : favorableLevel ω ε s := by
  unfold favorableLevel at hr ⊢
  have hinput : (2 : ℝ)^(-(s : ℝ)) ≤ (2 : ℝ)^(-(r : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    exact neg_le_neg (Nat.cast_le.mpr hrs)
  have hvalues : ω ((2 : ℝ)^(-(s : ℝ))) ≤ ω ((2 : ℝ)^(-(r : ℝ))) :=
    hmono (Real.rpow_pos_of_pos (by norm_num) _).le
      (Real.rpow_pos_of_pos (by norm_num) _).le hinput
  have hfactor : (1-ε)*(1+ε/2) ≤ 1-ε/2 := by
    nlinarith [sq_nonneg ε]
  have hproduct : (1-ε)*(s : ℝ) ≤ (1-ε/2)*(r : ℝ) := by
    calc
      (1-ε)*(s : ℝ) ≤ (1-ε)*((1+ε/2)*(r : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (by linarith)
      _ = ((1-ε)*(1+ε/2))*(r : ℝ) := by ring
      _ ≤ (1-ε/2)*(r : ℝ) :=
        mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg r)
  exact hvalues.trans (hr.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hproduct)))

/-- The counting direction needs no monotonicity of the modulus. -/
theorem FavorableLowerDensity.powerWindows {ω : ℝ → ℝ}
    (h : FavorableLowerDensity ω) : FavorablePowerWindows ω := by
  intro ε hε
  obtain ⟨c, hc, N, hcount⟩ := h ε hε
  obtain ⟨B, hB⟩ := exists_nat_gt (max 2 (2/c))
  have hBtwo : (2 : ℝ) < B := (le_max_left _ _).trans_lt hB
  have hBc : 2/c < (B : ℝ) := (le_max_right _ _).trans_lt hB
  have hBprod : 1 < c*(B : ℝ) := by
    have hprod := (div_lt_iff₀ hc).mp hBc
    nlinarith
  have hBone : 1 ≤ B := by
    exact_mod_cast (show (1 : ℝ) ≤ B by linarith)
  refine ⟨(B : ℝ), by linarith, max N 1, ?_⟩
  intro R hR
  have hRN : N ≤ R := (le_max_left _ _).trans hR
  have hRone : 1 ≤ R := (le_max_right _ _).trans hR
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hRone)
  have hRBR : R ≤ B*R := by
    simpa only [one_mul] using Nat.mul_le_mul_right R hBone
  have hdensity := hcount (B*R) (hRN.trans hRBR)
  by_contra hnone
  have hsubset :
      ((Finset.Icc 1 (B*R)).filter (fun r => favorableLevel ω ε r)) ⊆
        Finset.range R := by
    intro r hr
    obtain ⟨hrange, hgood⟩ := Finset.mem_filter.mp hr
    have hrupper : (r : ℝ) ≤ (B : ℝ)*(R : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hrange).2
    have hrlt : r < R := by
      by_contra hnot
      exact hnone ⟨r, le_of_not_gt hnot, hrupper, hgood⟩
    exact Finset.mem_range.mpr hrlt
  have hcard :
      ((Finset.Icc 1 (B*R)).filter (fun r => favorableLevel ω ε r)).card ≤ R := by
    simpa only [Finset.card_range] using Finset.card_le_card hsubset
  have hupper : c*((B*R : ℕ) : ℝ) ≤ (R : ℝ) :=
    hdensity.trans (Nat.cast_le.mpr hcard)
  have hstrict : (R : ℝ) < c*(B : ℝ)*(R : ℝ) := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hBprod hRpos
  rw [Nat.cast_mul] at hupper
  nlinarith

/-- At every large cutoff R, recurrence at floor(R/(2A)) supplies a
stronger favorable level r.  The whole interval
[r,r+floor(epsilon*r/2)] lies below R and is favorable.  Its cardinality
gives a positive lower bound at every such R, not merely along a subsequence. -/
theorem FavorablePowerWindows.lowerDensity {ω : ℝ → ℝ}
    (hmono : MonotoneOn ω (Ici 0)) (h : FavorablePowerWindows ω) :
    FavorableLowerDensity ω := by
  intro ε hε
  let δ : ℝ := min ε (1/2)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδhalf : δ ≤ 1/2 := min_le_right _ _
  obtain ⟨A, hA, N, hwindow⟩ := h (δ/2) (by positivity)
  have hApos : 0 < A := by linarith
  have htwoA : 0 < 2*A := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2*A*((N : ℝ)+2))
  refine ⟨δ/(8*A), by positivity, N₀, ?_⟩
  intro R hR
  have hRlarge : 2*A*((N : ℝ)+2) < (R : ℝ) :=
    hN₀.trans_le (Nat.cast_le.mpr hR)
  have hquotient : (N : ℝ)+2 < (R : ℝ)/(2*A) := by
    apply (lt_div_iff₀ htwoA).mpr
    nlinarith [hRlarge]
  have hquotient_two : 2 ≤ (R : ℝ)/(2*A) := by
    have hNnonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith
  let n : ℕ := ⌊(R : ℝ)/(2*A)⌋₊
  have hNn : N ≤ n := Nat.le_floor (by linarith [hquotient])
  have hnone : 1 ≤ n := Nat.le_floor (by linarith [hquotient_two])
  have hnupper : (n : ℝ) ≤ (R : ℝ)/(2*A) :=
    Nat.floor_le (by linarith [hquotient_two])
  have hnlower : (R : ℝ)/(4*A) ≤ (n : ℝ) := by
    have hgap : (R : ℝ)/(2*A) < (n : ℝ)+1 := Nat.lt_floor_add_one _
    calc
      (R : ℝ)/(4*A) = ((R : ℝ)/(2*A))/2 := by
        field_simp [ne_of_gt hApos] <;> ring
      _ ≤ (n : ℝ) := by linarith
  obtain ⟨r, hnr, hrupper, hgood⟩ := hwindow n hNn
  have hrone : 1 ≤ r := hnone.trans hnr
  have hrnonneg : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hrlower : (R : ℝ)/(4*A) ≤ (r : ℝ) :=
    hnlower.trans (Nat.cast_le.mpr hnr)
  have hrtwo : 2*(r : ℝ) ≤ (R : ℝ) := by
    have hnlarge : (n : ℝ)*(2*A) ≤ (R : ℝ) :=
      (le_div_iff₀ htwoA).mp hnupper
    nlinarith [hrupper, hnlarge]
  let L : ℕ := ⌊δ*(r : ℝ)/2⌋₊
  have hLupper : (L : ℝ) ≤ δ*(r : ℝ)/2 :=
    Nat.floor_le (by positivity)
  have hLlower : δ*(r : ℝ)/2 ≤ (L : ℝ)+1 :=
    (Nat.lt_floor_add_one _).le
  have hLr : (L : ℝ) ≤ (r : ℝ) := by
    have hδr := mul_le_mul_of_nonneg_right hδhalf hrnonneg
    linarith
  have hrL : r+L ≤ R := by
    have hrLreal : (r : ℝ)+(L : ℝ) ≤ (R : ℝ) := by linarith
    exact_mod_cast hrLreal
  have hsubset : Finset.Icc r (r+L) ⊆
      ((Finset.Icc 1 R).filter (fun s => favorableLevel ω ε s)) := by
    intro s hs
    obtain ⟨hrs, hsupper⟩ := Finset.mem_Icc.mp hs
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hrone.trans hrs, hsupper.trans hrL⟩, ?_⟩
    apply favorableLevel_mono_exponent hδε
    apply favorableLevel_of_forward_interval hmono hδ hδhalf hrs _ hgood
    have hsreal : (s : ℝ) ≤ (r : ℝ)+(L : ℝ) := by exact_mod_cast hsupper
    nlinarith
  have hcard : (Finset.Icc r (r+L)).card = L+1 := by
    rw [Nat.card_Icc]
    omega
  calc
    δ/(8*A)*(R : ℝ) = (δ/2)*((R : ℝ)/(4*A)) := by
      field_simp [ne_of_gt hApos] <;> ring
    _ ≤ (δ/2)*(r : ℝ) := mul_le_mul_of_nonneg_left hrlower (by positivity)
    _ = δ*(r : ℝ)/2 := by ring
    _ ≤ (L : ℝ)+1 := hLlower
    _ = ((Finset.Icc r (r+L)).card : ℝ) := by rw [hcard, Nat.cast_add, Nat.cast_one]
    _ ≤ (((Finset.Icc 1 R).filter (fun s => favorableLevel ω ε s)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsubset)

/-- All-exponent equivalence for any modulus monotone on nonnegative
scales.  Nonnegativity and convergence to zero are unnecessary for this
counting equivalence and are not substituted for monotonicity. -/
theorem favorable_density_iff_windows_of_monotone {ω : ℝ → ℝ}
    (hmono : MonotoneOn ω (Ici 0)) :
    FavorableLowerDensity ω ↔ FavorablePowerWindows ω :=
  ⟨fun h => h.powerWindows, fun h => FavorablePowerWindows.lowerDensity hmono h⟩

end RitzPk.Completion.Public
