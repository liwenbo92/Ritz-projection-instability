import RitzPk.IntervalV8Constant
noncomputable section
set_option autoImplicit false
namespace RitzPk.IntervalV8
open MeasureTheory Set Filter
open scoped ContDiff
variable {a b : ℝ} {g w φ : ℝ → ℝ}

variable {u : ℝ → ℝ} {K : ℝ}

structure WeakData (a b K : ℝ) (u g w : ℝ → ℝ) : Prop where
  value : IntervalIntegrable u volume a b
  first : IntervalIntegrable g volume a b
  second : IntervalIntegrable w volume a b
  trace : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
    (∫ x in a..b, u x * deriv φ x) = -∫ x in a..b, g x * φ x
  weak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ioo a b →
    (∫ x in a..b, g x * deriv φ x) = -∫ x in a..b, w x * φ x
  bound : ∀ᵐ x, x ∈ Icc a b → |w x| ≤ K

theorem prim_cont (hg : IntervalIntegrable g volume a b) :
    ContinuousOn (prim a g) (uIcc a b) :=
  (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).continuousOn

theorem value_rep (hab : a < b) (hu : IntervalIntegrable u volume a b)
    (hg : IntervalIntegrable g volume a b)
    (trace : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      (∫ x in a..b, u x * deriv φ x) = -∫ x in a..b, g x * φ x) :
    prim a g a = 0 ∧ prim a g b = 0 ∧ ∀ᵐ x, x ∈ Icc a b → u x = prim a g x := by
  have hb : prim a g b = 0 := by
    simpa [prim] using (trace (fun _ => 1) contDiff_const).symm
  refine ⟨by simp [prim],hb,?_⟩
  suffices hz : ∀ᵐ x, x ∈ Icc a b → u x - prim a g x = 0 by
    simpa only [sub_eq_zero] using hz
  apply weak_zero hab (hu.sub (prim_cont hg).intervalIntegrable)
  intro ψ hψ _
  obtain ⟨hc,hd⟩ := smooth_prim a hψ
  have he := trace _ hc
  have hp := parts hg hc
  rw [hd] at he
  rw [hd,hb,zero_mul,zero_sub] at hp
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub (hu.mul_continuousOn hψ.continuous.continuousOn)
    ((prim_cont hg).intervalIntegrable.mul_continuousOn hψ.continuous.continuousOn),
    he,hp,sub_self]


/-- The nodal identity only uses the first weak derivative and the zero trace. -/
theorem weak_nodal {N : ℕ} {t : ℕ → ℝ}
    (hN : 0 < N) (ht : ∀ i, i < N → t i < t (i+1))
    (hu : IntervalIntegrable u volume (t 0) (t N))
    (hg : IntervalIntegrable g volume (t 0) (t N))
    (trace : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ →
      (∫ x in t 0..t N, u x * deriv φ x) = -∫ x in t 0..t N, g x * φ x) :
    ∃ U : ℝ → ℝ, (∀ᵐ x, x ∈ Icc (t 0) (t N) → u x = U x) ∧
      ContinuousOn U (Icc (t 0) (t N)) ∧ IntervalV5.Solves N t g (U ∘ t) ∧
      ∀ v, IntervalV5.Solves N t g v → ∀ i, i ≤ N → v i = U (t i) := by
  have hm : ∀ i j, i ≤ j → j ≤ N → t i ≤ t j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (ht j hj).le
  obtain ⟨ha,hb,he⟩ := value_rep ((ht 0 hN).trans_le (hm 1 N hN le_rfl)) hu hg trace
  have hs : IntervalV5.Solves N t g (prim (t 0) g ∘ t) := by
    refine ⟨ha,hb,fun z _ _ => Finset.sum_congr rfl ?_⟩
    intro i hi
    have h := Finset.mem_range.mp hi
    have h₁ := Icc_subset_uIcc (show t i ∈ Icc (t 0) (t N) from
      ⟨hm _ _ (Nat.zero_le _) h.le, hm _ _ h.le le_rfl⟩)
    have h₂ := Icc_subset_uIcc (show t (i+1) ∈ Icc (t 0) (t N) from
      ⟨hm _ _ (Nat.zero_le _) h, hm _ _ h le_rfl⟩)
    have heq := intervalIntegral.integral_add_adjacent_intervals
      (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc h₁))
      (hg.mono_set (uIcc_subset_uIcc h₁ h₂))
    rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_mul_const,
      ← mul_assoc,IntervalV5.slopeAt,mul_div_cancel₀ _ (sub_pos.mpr (ht i h)).ne']
    simp only [Function.comp_apply,prim,← heq,add_sub_cancel_left]
  exact ⟨_,he,(prim_cont hg).mono Icc_subset_uIcc,hs,fun _ hv => IntervalV5.unique ht hv hs⟩

theorem slope_rep (hab : a < b) (h : WeakData a b K u g w) :
    ∃ G : ℝ → ℝ, ContinuousOn G (uIcc a b) ∧ (∀ᵐ x, x ∈ Icc a b → g x = G x) ∧
      ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, |G y - G z| ≤ K * |y-z| := by
  have hp := prim_cont h.second
  have hz : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo a b →
      (∫ x in a..b, (g x - prim a w x) * deriv ψ x) = 0 := by
    intro ψ hψ hs
    have hc := (hψ.continuous_deriv (by simp)).continuousOn (s := uIcc a b)
    have hb : ψ b = 0 := image_eq_zero_of_notMem_tsupport (fun hh => lt_irrefl b (hs hh).2)
    simp only [sub_mul]
    rw [intervalIntegral.integral_sub (h.first.mul_continuousOn hc)
      (hp.intervalIntegrable.mul_continuousOn hc),h.weak _ hψ hs,parts h.second hψ,hb]
    ring
  obtain ⟨c,hc⟩ := weak_constant hab (h.first.sub hp.intervalIntegrable) hz
  refine ⟨fun x => c + prim a w x,continuousOn_const.add hp,
    hc.mono (fun x hx hmem => sub_eq_iff_eq_add.mp (hx hmem)),?_⟩
  intro y hy z hz'
  have hi : (∫ t in a..z, w t) + (∫ t in z..y, w t) = ∫ t in a..y, w t :=
    intervalIntegral.integral_add_adjacent_intervals
      (h.second.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hz')))
      (h.second.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hz') (Icc_subset_uIcc hy)))
  simp only [prim]
  rw [← hi,add_sub_add_left_eq_sub,add_sub_cancel_left]
  simp only [← Real.norm_eq_abs (∫ t in z..y, w t)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [h.bound] with x hx hm
  rw [Real.norm_eq_abs]
  exact hx (uIcc_subset_Icc hz' hy (uIoc_subset_uIcc hm))

theorem deriv_rep (hab : a < b) {G : ℝ → ℝ} (hc : ContinuousOn G (uIcc a b))
    (he : ∀ᵐ x, x ∈ Icc a b → g x = G x) (x : ℝ) (hx : x ∈ Ioo a b) :
    HasDerivAt (prim a g) (G x) x := by
  rw [uIcc_of_le hab.le] at hc
  have hn := Icc_mem_nhds hx.1 hx.2
  have hi : IntegrableOn G (Icc a b) volume := hc.integrableOn_Icc
  have hd : HasDerivAt (prim a G) (G x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.1.le).mpr
        (hi.mono_set (Icc_subset_Icc_right hx.2.le)))
      ⟨_,hn,hi.aestronglyMeasurable⟩ (hc.continuousAt hn)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  apply intervalIntegral.integral_congr_ae
  filter_upwards [he] with t ht hm
  exact ht (uIcc_subset_Icc (left_mem_Icc.mpr hab.le) hy (uIoc_subset_uIcc hm))

end RitzPk.IntervalV8
