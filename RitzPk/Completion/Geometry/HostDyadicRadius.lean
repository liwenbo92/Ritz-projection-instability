import RitzMain.Realization.ScaleSelection

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.ScaleSelection Filter
open scoped Topology

theorem exists_host_dyadic_radius (rstar cr s₀ : ℝ)
    (hrstar : 0<rstar) (hcr : 0<cr) (hs₀ : 0<s₀)
    (hstruct : cr≤rstar*s₀) :
    ∀ h s : ℝ, 0<h → h≤1 → s₀≤s →
    ∃ N : ℕ,
      0<rstar*dyadic N ∧
      (cr*h^2/s)/2<rstar*dyadic N ∧
      rstar*dyadic N≤cr*h^2/s ∧
      rstar*dyadic N≤rstar ∧
      ∀ n : ℕ, n<N → cr*h^2/s<rstar*dyadic n := by
  intro h s hh hh1 hs
  have hspos : 0<s := hs₀.trans_le hs
  let t : ℝ := cr*h^2/s
  have ht : 0<t := div_pos (mul_pos hcr (sq_pos_of_pos hh)) hspos
  have hsq : h^2≤1 := pow_le_one₀ hh.le hh1
  have htstar : t≤rstar := by
    apply (div_le_iff₀ hspos).mpr
    calc
      cr*h^2≤cr := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq hcr.le
      _≤rstar*s₀ := hstruct
      _≤rstar*s := mul_le_mul_of_nonneg_left hs hrstar.le
  have hlim : Tendsto (fun n => rstar*dyadic n) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul rstar
  have hex : ∃ n : ℕ, rstar*dyadic n≤t := by
    obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds ht)).exists
    exact ⟨n,hn.le⟩
  let N : ℕ := Nat.find hex
  have hupper : rstar*dyadic N≤t := Nat.find_spec hex
  have hcoarse (n : ℕ) (hn : n<N) : t<rstar*dyadic n :=
    lt_of_not_ge (Nat.find_min hex hn)
  have hlower : t/2<rstar*dyadic N := by
    cases hN : N with
    | zero =>
      simpa only [hN,dyadic,pow_zero,mul_one] using (half_lt_self ht).trans_le htstar
    | succ n =>
      have hprev : t<rstar*dyadic n := hcoarse n (by omega)
      have heq : rstar*dyadic N=(rstar*dyadic n)/2 := by
        rw [hN]; unfold dyadic; rw [pow_succ]
        ring
      rw [hN] at heq; rw [heq]
      exact div_lt_div_of_pos_right hprev (by norm_num)
  exact ⟨N,mul_pos hrstar (dyadic_pos N),hlower,hupper,hupper.trans htstar,hcoarse⟩

/-- The actual half-target radius yields exactly the original reference
minimum order. It is a scalar consumer, not an assumed mesh bound. -/
theorem canonical_low_scale_minimum_budget
    (Cm cr C₀ h s r : ℝ)
    (hCm : 0<Cm) (hcr : 0<cr) (hC₀ : 0<C₀) (hh : 0<h) (hs : 0<s)
    (hr : (cr*h^2/s)/2≤r) :
    (Cm*cr/(2*C₀))*h^3/s≤(r/C₀)*(Cm*h) := by
  calc
    _=((Cm/C₀)*h)*((cr*h^2/s)/2) := by field_simp [hC₀.ne',hs.ne'] <;> ring
    _≤((Cm/C₀)*h)*r :=
      mul_le_mul_of_nonneg_left hr (mul_nonneg (div_nonneg hCm.le hC₀.le) hh.le)
    _=(r/C₀)*(Cm*h) := by ring

end RitzPk.Completion.Geometry.Host
