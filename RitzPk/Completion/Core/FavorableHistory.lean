import RitzPk.Completion.Core.FavorableBoundary
import RitzPk.Completion.Core.PolynomialHistoryBudgets

/-!
# P09 scalar clocks with all earlier births retained

Work in unit dyadic coordinates. A fixed scale unit in the physical
estimates can be paid through A,D and the grading multiplier. The fine
level is selected first. Rounding the coarse level down preserves the
interpolation budget, and its one-unit cost is paid in the first rank.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open AvailableScales RitzMain.Analysis.Sobolev

theorem interpolation_of_good {q : ℕ} (hq : 1 ≤ q) {ω : ℝ → ℝ}
    {m r : ℕ} {β : ℝ} (hm : (m : ℝ) ≤ β*(r : ℝ))
    (hgood : favorableLevel ω ((q : ℝ)*(1-β)) r) :
    polynomialInterpolationError q ω (polynomialDyadicScale 1 r) ≤
      (polynomialDyadicScale 1 m)^q := by
  have hq' : ((q-1 : ℕ) : ℝ) = (q : ℝ)-1 := by
    rw [Nat.cast_sub hq,Nat.cast_one]
  unfold favorableLevel at hgood
  simp only [FavorableSelection.two_rpow] at hgood
  simp only [polynomialInterpolationError,scale_exp,one_mul]
  apply (mul_le_mul_of_nonneg_left hgood (pow_nonneg (exp₂_pos _).le (q-1))).trans
  rw [← exp₂_nat_mul,← exp₂_nat_mul,← exp₂_add,hq']
  exact exp₂_mono (by linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg q)])

theorem favorable_history {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
    (P : BoundaryPresentation Ω q) (hq : 1 ≤ q)
    (hgood : FavorableLowerDensity (commonBoundaryModulus P))
    {A D Λ ν ρ : ℝ} (hA : 0 < A) (hD : 0 < D) (hΛ : 0 < Λ)
    (hν : 1 < ν) (hρ : 0 < ρ) (start gap : ℕ) :
    ∃ (m r : ℕ → ℕ) (T B : ℕ), ∀ j,
      start ≤ m j ∧ m j ≤ r j ∧ m j + gap + 1 ≤ m (j+1) ∧
      m (j+1) + r j ≤ m j + r (j+1) ∧ r j ≤ T+B*(j+1) ∧
      polynomialInterpolationError q (fun t => A*commonBoundaryModulus P (D*t))
        (scale 1 r j) ≤ (scale 1 m j)^q ∧
      retainedHistoryFloor (scale 1 r) (scale 1 m) ρ j = scale 1 r j ∧
      Λ*(scale 1 m j)^ν ≤ retainedHistoryFloor (scale 1 r) (scale 1 m) ρ j := by
  have hν0 := zero_lt_one.trans hν
  obtain ⟨β,hβl,hβu⟩ := exists_between (show 1/ν < 1 by
    exact (div_lt_iff₀ hν0).mpr (by simpa only [one_mul] using hν))
  have hβ := (div_pos zero_lt_one hν0).trans hβl
  have hs : 0 < ν*β-1 := sub_pos.mpr (by
    simpa only [mul_comm] using (div_lt_iff₀ hν0).mp hβl)
  have hu := sub_pos.mpr hβu
  obtain ⟨N₀,_,_,hn₀⟩ := choose_step hβ (start : ℝ) 0
  obtain ⟨N,hn,_,hpay⟩ := choose_step hs (log₂ (Λ*1^ν/1)+ν) N₀
  obtain ⟨M₀,_,_,hskip⟩ := choose_step hβ ((gap : ℝ)+1) 0
  obtain ⟨M,hm,hpos,hbirth⟩ := choose_step hu (-log₂ ρ) M₀
  have hε := mul_pos (Nat.cast_pos.mpr (show 0 < q by omega) : (0 : ℝ) < q) hu
  obtain ⟨r,T,B,h⟩ := favorable_boundary_schedule P hgood A D _ hA hD hε N M hpos
  let m (j : ℕ) := ⌊β*(r j : ℝ)⌋₊
  have lo (j : ℕ) : (m j : ℝ) ≤ β*(r j : ℝ) :=
    Nat.floor_le (mul_nonneg hβ.le (Nat.cast_nonneg _))
  have hi (j : ℕ) : β*(r j : ℝ) < (m j : ℝ)+1 := Nat.lt_floor_add_one _
  have large (j : ℕ) : N ≤ r j := (Nat.le_add_right _ _).trans (h j).2.1
  have step (j : ℕ) : (r j : ℝ)+(M : ℝ) ≤ (r (j+1) : ℝ) := by
    exact_mod_cast (h j).2.2.1
  have retained (j : ℕ) :
      retainedHistoryFloor (scale 1 r) (scale 1 m) ρ j = scale 1 r j := by
    apply floor_eq_of_excess zero_lt_one hρ
    intro i
    have hmi : M*(i+1) ≤ r i := (Nat.le_add_left _ _).trans (h i).2.1
    have hmi' : (M : ℝ)*((i+1 : ℕ) : ℝ) ≤ r i := by exact_mod_cast hmi
    have h1 := mul_le_mul_of_nonneg_left hmi' hu.le
    have h2 := mul_le_mul_of_nonneg_right hbirth.le (Nat.cast_nonneg (i+1))
    linarith [lo i]
  refine ⟨m,r,T,B,fun j => ⟨?_,?_,?_,?_,(h j).2.2.2,
    interpolation_of_good hq (lo j) (h j).1,retained j,?_⟩⟩
  · apply Nat.le_floor
    exact hn₀.le.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (hn.trans (large j))) hβ.le)
  · exact Nat.cast_le.mp ((lo j).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hβu.le (Nat.cast_nonneg (r j))))
  · apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
    have h1 := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm : (M₀ : ℝ) ≤ M) hβ.le
    linarith [lo j,mul_le_mul_of_nonneg_left (step j) hβ.le]
  · have hle : r j ≤ r (j+1) := (Nat.le_add_right _ _).trans (h j).2.2.1
    have h1 := mul_nonneg hu.le (sub_nonneg.mpr (Nat.cast_le.mpr hle :
      (r j : ℝ) ≤ r (j+1)))
    have hlt : ((m (j+1)+r j : ℕ) : ℝ) < ((m j+r (j+1)+1 : ℕ) : ℝ) := by
      simp only [Nat.cast_add,Nat.cast_one]
      linarith [lo (j+1),hi j]
    exact Nat.le_of_lt_succ (Nat.cast_lt.mp hlt)
  · rw [retained]
    apply grading_of_bare_exponents zero_lt_one hΛ
    have h1 := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (large j) : (N : ℝ) ≤ r j) hs.le
    linarith [mul_lt_mul_of_pos_left (hi j) hν0]

end RitzPk.Completion.Public.PolynomialHistory
