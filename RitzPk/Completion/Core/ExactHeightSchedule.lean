import RitzPk.Completion.Public.SuppliedScheduleBounds

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open Filter RitzMain.Analysis.ScaleSelection Public.SuppliedFamily
open scoped Topology Classical

theorem select_height_windows (f : ℕ → ℕ) (hf : StrictMono f)
    (N : ℕ) (hw : ∀ t, f 0 ≤ t → ∃ j, t ≤ f j ∧ f j ≤ 2*t+N)
    (T : ℕ → ℕ) (hT : Monotone T) (hT' : Tendsto T atTop atTop)
    (hstart : f 0 ≤ T 0) :
    ∃ j : ℕ → ℕ, Monotone j ∧ Tendsto j atTop atTop ∧
      (∀ J, T J ≤ f (j J) ∧ f (j J) ≤ 2*T J+N) ∧
      ∀ J i, T J ≤ f i → j J ≤ i := by
  have hex (J : ℕ) : ∃ i, T J ≤ f i :=
    (hf.tendsto_atTop.eventually (eventually_ge_atTop (T J))).exists
  let j := fun J => Nat.find (hex J)
  have lower (J : ℕ) : T J ≤ f (j J) := Nat.find_spec (hex J)
  have first (J i : ℕ) (h : T J ≤ f i) : j J ≤ i := Nat.find_min' (hex J) h
  refine ⟨j,fun a b hab => first a (j b) ((hT hab).trans (lower b)),?_,?_,first⟩
  · apply Filter.tendsto_atTop.mpr
    intro i
    filter_upwards [hT'.eventually (eventually_ge_atTop (f i))] with J hJ
    exact hf.le_iff_le.mp (hJ.trans (lower J))
  · intro J
    obtain ⟨i,hi,hi'⟩ := hw (T J) (hstart.trans (hT (Nat.zero_le J)))
    exact ⟨lower J,(hf.monotone (first J i hi)).trans hi'⟩

/-- On a complete tail of levels, the first crossing hits the target
exactly. This implication is used only on the surplus branch. -/
theorem height_window_schedule_with_dense (f : ℕ → ℕ) (hf : StrictMono f)
    (N : ℕ) (hw : ∀ t, f 0 ≤ t → ∃ j, t ≤ f j ∧ f j ≤ 2*t+N)
    (start : ℕ) {a b ρ B Λ ν ell : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B) (hΛ : 0 < Λ)
    (hν : 1 < ν) (hell : 0 < ell) :
    ∃ (j : ℕ → ℕ) (L : ℝ), 0 < L ∧ Monotone j ∧ Tendsto j atTop atTop ∧
      ((∀ t, f 0 ≤ t → ∃ i, f i = t) → StrictMono j) ∧
      (∀ J, start ≤ f (j J) ∧ dyadic (f (j J))*B^J ≤ (1/4:ℝ)^J) ∧
      ∀ μ H : ℕ → ℝ,
        (∀ J, 1 ≤ J → μ J ≤ H J ∧ a*dyadic (f (j J))*ρ^J ≤ μ J ∧
          H J ≤ b*dyadic (f (j J))) →
        (∀ J, 1 ≤ J → 0 < μ J ∧ Λ*(H J)^ν ≤ μ J ∧
          logScale ell (μ J) ≤ L*(1+(J:ℝ))) ∧ Tendsto H atTop (𝓝 0) := by
  have hlim : Tendsto (fun n => b*dyadic n) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul b
  obtain ⟨m,hm,hsmall⟩ := ((eventually_ge_atTop (max start (f 0))).and
    (hlim.eventually (gt_mem_nhds hell))).exists
  obtain ⟨n,M,hn,hM,hth,hE⟩ := linearLevel_exists ha hb hρ hρ1 hB hΛ hν m
  have hmono : Monotone (linearLevel n M) :=
    fun _ _ hij => Nat.add_le_add le_rfl (Nat.mul_le_mul_left M hij)
  have large (J : ℕ) : max start (f 0) ≤ linearLevel n M J :=
    hm.trans (hn.trans (Nat.le_add_right _ _))
  obtain ⟨j,hj,hjt,hw',hfirst⟩ := select_height_windows f hf N hw (linearLevel n M) hmono
    (linearLevel_tendsto n M (by omega)) ((le_max_right _ _).trans (large 0))
  let α := min 1 (a/ell)
  have hα : 0 < α := lt_min zero_lt_one (div_pos ha hell)
  have ha' : α*ell ≤ a := (le_div_iff₀ hell).mp (min_le_right _ _)
  obtain ⟨L,hL,hlog⟩ := exists_linear_actual_log_bound hα (min_le_left _ _) hρ hρ1
    (2*n+N) (2*M)
  refine ⟨j,L,hL,hj,hjt,?_,?_,?_⟩
  · intro hdense
    have heq (J : ℕ) : f (j J) = linearLevel n M J := by
      obtain ⟨i,hi⟩ := hdense _ ((le_max_right _ _).trans (large J))
      exact le_antisymm ((hf.monotone (hfirst J i hi.ge)).trans_eq hi) (hw' J).1
    apply strictMono_nat_of_lt_succ
    intro J
    apply hf.lt_iff_lt.mp
    rw [heq,heq]
    simp only [linearLevel,Nat.mul_add,Nat.mul_one]
    omega
  · intro J
    exact ⟨(le_max_left _ _).trans ((large J).trans (hw' J).1),
      (mul_le_mul_of_nonneg_right (dyadic_le_of_le (hw' J).1)
        (pow_nonneg hB J)).trans (hE J)⟩
  · intro μ H hmesh
    have hpos (J : ℕ) (hJ : 1 ≤ J) : 0 < μ J :=
      (mul_pos (mul_pos ha (dyadic_pos _)) (pow_pos hρ J)).trans_le (hmesh J hJ).2.1
    constructor
    · intro J hJ
      obtain ⟨horder,hmin,hmax⟩ := hmesh J hJ
      have hlo := (hth J).trans (hw' J).1
      have hhi : f (j J) ≤ linearLevel (2*n+N) (2*M) J := by
        refine (hw' J).2.trans_eq ?_
        unfold linearLevel
        ring
      have hμ : μ J ≤ ell := by
        have hm' : m ≤ f (j J) := hn.trans ((Nat.le_add_right n (M*J)).trans (hw' J).1)
        exact horder.trans (hmax.trans ((mul_le_mul_of_nonneg_left
          (dyadic_le_of_le hm') hb.le).trans hsmall.le))
      refine ⟨hpos J hJ,grading_of_later_selected_scale ha hb hρ hΛ hν
        m _ J hlo horder hmin hmax,hlog J ell (μ J) hell hμ ?_⟩
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul ha' (dyadic_le_of_le hhi) (dyadic_pos _).le ha.le)
        (pow_nonneg hρ.le J)).trans hmin
    · have ht := hlim.comp (hf.tendsto_atTop.comp hjt)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
      · filter_upwards [eventually_ge_atTop (1:ℕ)] with J hJ
        exact (hpos J hJ).le.trans (hmesh J hJ).1
      · filter_upwards [eventually_ge_atTop (1:ℕ)] with J hJ
        exact (hmesh J hJ).2.2

theorem height_window_schedule (f : ℕ → ℕ) (hf : StrictMono f)
    (N : ℕ) (hw : ∀ t, f 0 ≤ t → ∃ j, t ≤ f j ∧ f j ≤ 2*t+N)
    (start : ℕ) {a b ρ B Λ ν ell : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hB : 0 ≤ B) (hΛ : 0 < Λ)
    (hν : 1 < ν) (hell : 0 < ell) :
    ∃ (j : ℕ → ℕ) (L : ℝ), 0 < L ∧ Monotone j ∧ Tendsto j atTop atTop ∧
      (∀ J, start ≤ f (j J) ∧ dyadic (f (j J))*B^J ≤ (1/4:ℝ)^J) ∧
      ∀ μ H : ℕ → ℝ,
        (∀ J, 1 ≤ J → μ J ≤ H J ∧ a*dyadic (f (j J))*ρ^J ≤ μ J ∧
          H J ≤ b*dyadic (f (j J))) →
        (∀ J, 1 ≤ J → 0 < μ J ∧ Λ*(H J)^ν ≤ μ J ∧
          logScale ell (μ J) ≤ L*(1+(J:ℝ))) ∧ Tendsto H atTop (𝓝 0) := by
  obtain ⟨j,L,hL,hj,ht,_,hstart,hfinish⟩ :=
    height_window_schedule_with_dense f hf N hw start ha hb hρ hρ1 hB hΛ hν hell
  exact ⟨j,L,hL,hj,ht,hstart,hfinish⟩

end RitzPk.Completion
