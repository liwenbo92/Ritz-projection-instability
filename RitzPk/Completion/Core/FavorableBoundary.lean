import RitzPk.Completion.Core.BoundaryModulus
import RitzPk.Completion.Core.FavorableSelection
import RitzPk.Completion.Core.PolynomialScalarClock

/-!
# The original finite boundary pieces give one common good-level predicate

All constants and argument enlargements are paid before selecting the
separated levels. The conclusion only controls the boundary modulus.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter AvailableScales FavorableSelection
open scoped BigOperators Classical

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem boundary_subpower (P : BoundaryPresentation Ω q) (hP : P.HolderBelowOne) :
    SubpowerModulus (commonBoundaryModulus P) := by
  refine ⟨fun t _ => commonBoundaryModulus_nonneg P t,commonBoundaryModulus_monotoneOn P,?_⟩
  intro α hα hα1
  have h := hP α hα hα1
  unfold BoundaryPresentation.Holder TopDerivativeHolder at h
  choose C hC hosc using h
  let B := ∑ i, C i
  have hb : 0 ≤ B := Finset.sum_nonneg (fun i _ => hC i)
  refine ⟨1+B,by linarith,?_⟩
  intro t ht ht1
  have hpow : t ≤ t^α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' ht.le ht1 hα.le hα1.le
  unfold commonBoundaryModulus
  rw [abs_of_pos ht,add_mul,one_mul]
  apply add_le_add hpow
  apply Real.sSup_le
  · rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
    have hi : C i ≤ B := Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)
    exact (hosc i x hx y hy).trans (mul_le_mul hi
      (Real.rpow_le_rpow dist_nonneg hxy hα.le) (Real.rpow_nonneg dist_nonneg _) hb)
  · exact mul_nonneg hb (Real.rpow_nonneg ht.le _)

theorem subpower_favorable_tail {ω : ℝ → ℝ} (hω : SubpowerModulus ω)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in atTop, favorableLevel ω ε r := by
  let η := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  let α := 1-η/2
  obtain ⟨C,hC,h⟩ := hω.belowOne α (by dsimp [α]; linarith) (by dsimp [α]; linarith)
  obtain ⟨T,hT⟩ := exists_nat_gt (log₂ C/(η/2))
  refine eventually_atTop.mpr ⟨T,?_⟩
  intro r hr
  apply favorableLevel_mono_exponent (show η ≤ ε from min_le_left _ _)
  have hc := (div_lt_iff₀ (half_pos hη)).mp (hT.trans_le (Nat.cast_le.mpr hr))
  have hsmall : (2 : ℝ)^(-(r : ℝ)) ≤ 1 := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) (neg_nonpos.mpr (Nat.cast_nonneg r))
  unfold favorableLevel
  apply (h _ (Real.rpow_pos_of_pos (by norm_num) _) hsmall).trans
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),two_rpow,two_rpow]
  calc
    _ = exp₂ (log₂ C + -(r : ℝ)*α) := by rw [exp₂_add,exp₂_log₂ hC]
    _ ≤ _ := exp₂_mono (by dsimp only [α]; linarith)

theorem boundary_favorable (P : BoundaryPresentation Ω q) (hP : P.HolderBelowOne) :
    FavorableLowerDensity (commonBoundaryModulus P) := by
  have hs := boundary_subpower P hP
  apply FavorablePowerWindows.lowerDensity hs.monotone
  intro ε hε
  obtain ⟨T,hT⟩ := eventually_atTop.mp (subpower_favorable_tail hs hε)
  refine ⟨2,by norm_num,T,fun R hR => ⟨R,le_rfl,?_,hT R hR⟩⟩
  linarith [show (0 : ℝ) ≤ R from Nat.cast_nonneg R]

/-- The point where grading-dependent requests enter the selection.
A and D may include any fixed coefficient and dilation from the volume
and normal comparisons. Every j has its own good level. -/
theorem favorable_boundary_schedule (P : BoundaryPresentation Ω q)
    (hgood : FavorableLowerDensity (commonBoundaryModulus P))
    (A D ε : ℝ) (hA : 0 < A) (hD : 0 < D) (hε : 0 < ε)
    (N gap : ℕ) (hg : 0 < gap) :
    ∃ (u : ℕ → ℕ) (T B : ℕ), ∀ j,
      favorableLevel (fun t => A*commonBoundaryModulus P (D*t)) ε (u j) ∧
      N+gap*(j+1) ≤ u j ∧ u j + gap ≤ u (j+1) ∧ u j ≤ T+B*(j+1) := by
  obtain ⟨c,hc,T,hT⟩ := scaled_density (commonBoundaryModulus_monotoneOn P)
    hgood hA hD ε hε
  obtain ⟨u,B,hu⟩ := FavorableSelection.select
    (fun r => favorableLevel (fun t => A*commonBoundaryModulus P (D*t)) ε r)
    hc T hT N gap hg
  exact ⟨u,T,B,hu⟩

end RitzPk.Completion.Public
