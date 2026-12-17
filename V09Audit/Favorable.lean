import RitzPk.Completion.Core.PolynomialLevelSelection
import RitzPk.Completion.Core.UniversalReferenceClock

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open AvailableScales RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Filter
open scoped Topology
variable {q : ℕ} {A ρ ν : ℝ} {ω : ℝ → ℝ}

/-- Scalar form of the favorable boundary clock, applicable to volume oscillations. -/
theorem scalar_schedule (hmω : MonotoneOn ω (Set.Ici 0))
    (hgood : FavorableLowerDensity ω)
    (A D ε : ℝ) (hA : 0 < A) (hD : 0 < D) (hε : 0 < ε)
    (N gap : ℕ) (hg : 0 < gap) :
    ∃ (u : ℕ → ℕ) (T B : ℕ), ∀ j,
      favorableLevel (fun t => A*ω (D*t)) ε (u j) ∧
      N+gap*(j+1) ≤ u j ∧ u j + gap ≤ u (j+1) ∧ u j ≤ T+B*(j+1) := by
  obtain ⟨c,hc,T,hT⟩ := FavorableSelection.scaled_density hmω
    hgood hA hD ε hε
  obtain ⟨u,B,hu⟩ := FavorableSelection.select
    (fun r => favorableLevel (fun t => A*ω (D*t)) ε r)
    hc T hT N gap hg
  exact ⟨u,T,B,hu⟩

theorem scalar_history
    (hmω : MonotoneOn ω (Set.Ici 0)) (hq : 1 ≤ q)
    (hgood : FavorableLowerDensity ω)
    {A D Λ ν ρ : ℝ} (hA : 0 < A) (hD : 0 < D) (hΛ : 0 < Λ)
    (hν : 1 < ν) (hρ : 0 < ρ) (start gap : ℕ) :
    ∃ (m r : ℕ → ℕ) (T B : ℕ), ∀ j,
      start ≤ m j ∧ m j ≤ r j ∧ m j + gap + 1 ≤ m (j+1) ∧
      m (j+1) + r j ≤ m j + r (j+1) ∧ r j ≤ T+B*(j+1) ∧
      polynomialInterpolationError q (fun t => A*ω (D*t))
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
  obtain ⟨r,T,B,h⟩ := scalar_schedule hmω hgood A D _ hA hD hε N M hpos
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

theorem scalar_levels
    (hmω : MonotoneOn ω (Set.Ici 0)) (hq : 1 ≤ q)
    (hgood : FavorableLowerDensity ω)
    {D : ℝ} (hD : 0 < D) (hA : 0 < A) (hρ : 0 < ρ) (hν : 1 < ν) (start gap : ℕ) :
    ∃ W : Levels q (polynomialInterpolationError q (fun t => ω (D*t)))
      start gap, W.Paid A ν ρ := by
  obtain ⟨m,r,T,B,h⟩ := scalar_history hmω hq hgood zero_lt_one hD hA hν hρ start gap
  let W : Levels q (polynomialInterpolationError q
      (fun t => ω (D*t))) start gap := {
    m := m
    r := r
    ready := (h 0).1
    before := fun i => (h i).2.1
    step := fun i => (Nat.le_succ _).trans (h i).2.2.1
    dominates := fun i => (h i).2.2.2.1
    linear := by
      refine ⟨(T:ℝ)+B,by positivity,?_⟩
      intro i
      have hu : (r i:ℝ) ≤ T+(B:ℝ)*((i:ℝ)+1) := by exact_mod_cast (h i).2.2.2.2.1
      linarith [mul_nonneg (Nat.cast_nonneg T : (0:ℝ) ≤ T) (Nat.cast_nonneg i)]
    interpolation := fun i => by
      simpa only [one_mul,unit_scale_comp,Function.comp_apply] using (h i).2.2.2.2.2.1 }
  refine ⟨W,?_⟩
  intro i
  change A*dyadic (m i)^ν ≤ retainedHistoryFloor (dyadic ∘ r) (dyadic ∘ m) ρ i
  simpa only [unit_scale_comp,Function.comp_apply] using (h i).2.2.2.2.2.2.2

end RitzPk.Completion.Public.PolynomialHistory
