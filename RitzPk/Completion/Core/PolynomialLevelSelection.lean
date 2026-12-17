import RitzPk.Completion.Core.PolynomialLevels

/-! Power, universal and single-clock selections with identical indexing. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open AvailableScales RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Filter
open scoped Topology

variable {q : ℕ} {A ρ ν : ℝ}

theorem universal_levels {ω : ℝ → ℝ} (K : UniversalPolynomialClock q ω 1)
    (hA : 0 < A) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hν : 1 < ν) (start gap : ℕ) :
    ∃ W : Levels q (polynomialInterpolationError q ω) start gap,
      W.Paid A ν ρ ∧ ∃ N M, gap ≤ M ∧ W.m = coarse N M ∧ W.r = K.level ∘ W.m := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (K.eventual_affine_upper zero_lt_one)
  obtain ⟨M,N,hM,_,hN,_,h⟩ :=
    universal_grading K zero_lt_one hA hρ hρ' hν gap (start+T)
  let m := coarse N M
  have hm (i) : N ≤ m i := Nat.le_add_right _ _
  have hi (i) : m (i+1) = m i + M := coarse_gap N M i
  let W : Levels q (polynomialInterpolationError q ω) start gap := {
    m := m
    r := K.level ∘ m
    ready := (show start ≤ N by omega).trans (hm 0)
    before := fun i => K.finer _
    step := fun i => (Nat.add_le_add (le_refl (m i)) hM).trans (hi i).symm.le
    dominates := by
      intro i
      have hg := hi i
      have hle : m i ≤ m (i+1) := by omega
      have h1 := K.level_add_le (m i) (m (i+1)) hle
      change m (i+1) + K.level (m i) ≤ m i + K.level (m (i+1))
      omega
    linear := affine_bound (f := K.level ∘ m) (N := N) (M := M) (c := 1+1) (by norm_num)
      (fun i => hT _ ((show T ≤ N by omega).trans (hm i)))
    interpolation := by
      intro i
      change polynomialInterpolationError q ω (dyadic (K.level (m i))) ≤ dyadic (m i)^q
      simpa only [unit_scale] using K.errorBudget (m i) }
  refine ⟨W,?_,N,M,hM,rfl,rfl⟩
  intro i
  change A*dyadic (m i)^ν ≤ retainedHistoryFloor (dyadic ∘ (K.level ∘ m)) (dyadic ∘ m) ρ i
  simpa only [unit_scale_comp,Function.comp_apply] using h i

/-- Any power with slope strictly above one eventually overtakes the
same preselected subpower clock. No new volume realization is chosen. -/
theorem power_levels {ω : ℝ → ℝ} (K : UniversalPolynomialClock q ω 1)
    (hw : SubpowerModulus ω) (hA : 0 < A) (hρ : 0 < ρ)
    (hν : 1 < ν) (start gap : ℕ) :
    ∃ W : Levels q (polynomialInterpolationError q ω) start gap, W.Paid A ν ρ ∧
      ∃ s : ℝ, 1 < s ∧ s < ν ∧ ∃ N M, gap ≤ M ∧ W.m = coarse N M ∧
        W.r = shifted s 0 ∘ W.m ∧ ∀ i, dyadic (W.r i) ≤ dyadic (W.m i)*ρ^(i+1) := by
  obtain ⟨s,hs,hsv⟩ := exists_between hν
  let ε := (s-1)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hs)
  have ht : ∀ᶠ n in atTop, polynomialInterpolationError q ω (dyadic (shifted s 0 n)) ≤
      dyadic n ^ q := by
    filter_upwards [K.eventual_affine_upper he,eventually_ge_atTop (1:ℕ)] with n hn h1
    have hε : ε ≤ ε*(n:ℝ) := le_mul_of_one_le_right he.le (by exact_mod_cast h1)
    have hle : K.level n ≤ shifted s 0 n := by
      apply (Nat.cast_le (α := ℝ)).mp
      dsimp [ε] at hn hε
      linarith [shifted_lower s 0 n]
    simpa only [unit_scale] using K.errorBudget_of_level_le hw zero_lt_one n _ hle
  obtain ⟨W,hpaid,h⟩ := strict_levels hs hsv hA hρ ht start gap
  exact ⟨W,hpaid,s,hs,hsv,h⟩

/-- Literal equality of clocks. At q=1 this uses only the Lipschitz
control of the first derivative. A constant multiplying the interpolation
error belongs in the geometric comparison constant. -/
theorem single_levels (hA : 0 < A) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hν : 1 < ν)
    (q start gap : ℕ) :
    ∃ W : Levels q (fun t => t^q) start gap, W.Paid A ν ρ ∧
      ∃ N M, gap ≤ M ∧ W.m = coarse N M ∧ W.r = W.m := by
  obtain ⟨M,hM,_,hstep⟩ := choose_step (sub_pos.mpr hν) (-log₂ ρ) gap
  obtain ⟨N,hN,_,hoff⟩ := choose_step (sub_pos.mpr hν) (log₂ (A*1^ν/1)) start
  let m := coarse N M
  let W : Levels q (fun t => t^q) start gap := {
    m := m
    r := m
    ready := hN.trans (Nat.le_add_right _ _)
    before := fun _ => le_rfl
    step := fun i => (Nat.add_le_add (le_refl (m i)) hM).trans (coarse_gap N M i).symm.le
    dominates := fun _ => (Nat.add_comm _ _).le
    linear := affine_bound (f := m) (N := N) (M := M) (c := 1) zero_le_one
      (fun i => by dsimp [m]; linarith)
    interpolation := fun _ => le_rfl }
  refine ⟨W,?_,N,M,hM,rfl,rfl⟩
  intro j
  have ht : log₂ (A*1^ν/1)+(m j:ℝ)-((j+1:ℕ):ℝ)*log₂ ρ ≤ ν*(m j:ℝ) := by
    have hm : (m j:ℝ) = N+(M:ℝ)*((j+1:ℕ):ℝ) := coarse_cast N M j
    rw [hm]
    linarith [mul_le_mul_of_nonneg_right hstep.le (Nat.cast_nonneg (j+1))]
  exact (show A*dyadic (m j)^ν ≤ dyadic (m j)*ρ^(j+1) by
    simpa only [unit_scale] using grading_of_exponents (a := 1) zero_lt_one hA hρ ht).trans
      (W.weak hρ hρ' j)

theorem favorable_levels {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
    (P : BoundaryPresentation Ω q) (hq : 1 ≤ q)
    (hgood : FavorableLowerDensity (commonBoundaryModulus P))
    {D : ℝ} (hD : 0 < D) (hA : 0 < A) (hρ : 0 < ρ) (hν : 1 < ν) (start gap : ℕ) :
    ∃ W : Levels q (polynomialInterpolationError q (fun t => commonBoundaryModulus P (D*t)))
      start gap, W.Paid A ν ρ := by
  obtain ⟨m,r,T,B,h⟩ := favorable_history P hq hgood zero_lt_one hD hA hν hρ start gap
  let W : Levels q (polynomialInterpolationError q
      (fun t => commonBoundaryModulus P (D*t))) start gap := {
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
