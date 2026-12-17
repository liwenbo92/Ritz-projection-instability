import RitzPk.Completion.Core.PolynomialHistoryBudgets
import RitzPk.Completion.Core.UniversalReferenceClock
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The shifted critical C^q clock on a fixed actual realization

This endpoint uses no Hölder estimate. A multiplier-dependent shift first
pays the exact physical grading budget. The finite common volume modulus
then absorbs that fixed shift by continuity on a later geometric tail.
The first retained stage is on the tail, so every birth pays its own loss.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric AvailableScales
open scoped Topology Classical

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- A quantitative common choice over the finite closed reference cells.
No regularity of a change of reference realization is assumed. -/
theorem fullVolumeModulus_tends_zero (R : FixedRealization Ω)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q) :
    Tendsto (fullVolumeModulus R q) (𝓝 (0 : ℝ)) (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds_nhds.mpr
  intro ε hε
  have hhalf : 0 < ε/2 := half_pos hε
  have hpieces : ∀ i : Fin R.mesh.n, ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ (R.mesh.T i).refCell, ∀ y ∈ (R.mesh.T i).refCell, dist x y < r →
        ‖iteratedFDeriv ℝ q (R.mesh.T i).forward x -
          iteratedFDeriv ℝ q (R.mesh.T i).forward y‖ < ε/2 := by
    intro i
    let T := R.mesh.T i
    let G := reg i
    have hwithin : ContinuousOn
        (iteratedFDerivWithin ℝ q T.forward G.neighborhood) G.neighborhood :=
      G.regular.continuousOn_iteratedFDerivWithin le_rfl G.neighborhood_open.uniqueDiffOn
    have hglobal : ContinuousOn (iteratedFDeriv ℝ q T.forward) G.neighborhood :=
      hwithin.congr (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
        (f := T.forward) q G.neighborhood_open).symm
    have hcompact : IsCompact (R.mesh.T i).refCell := by
      rw [R.mesh.refSimplex]
      exact (Set.finite_range _).isCompact_convexHull ℝ
    have huc := hcompact.uniformContinuousOn_of_continuous (hglobal.mono G.contains)
    obtain ⟨r,hr,hm⟩ := Metric.uniformContinuousOn_iff.mp huc (ε/2) hhalf
    refine ⟨r,hr,?_⟩
    intro x hx y hy hxy
    simpa only [dist_eq_norm] using hm x hx y hy hxy
  choose radius hr hlocal using hpieces
  have hfin : (Finset.univ : Finset (Fin R.mesh.n)).Nonempty :=
    ⟨⟨0,R.mesh.nPos⟩,Finset.mem_univ _⟩
  let r := Finset.univ.inf' hfin radius
  have hrpos : 0 < r :=
    (Finset.lt_inf'_iff hfin (f := radius)).mpr (fun i _ => hr i)
  have hrle (i : Fin R.mesh.n) : r ≤ radius i :=
    Finset.inf'_le radius (Finset.mem_univ i)
  refine ⟨min (ε/2) r,lt_min hhalf hrpos,?_⟩
  intro t ht
  have ht' : |t| < min (ε/2) r := by simpa only [Real.dist_eq,sub_zero] using ht
  have hs : sSup {v : ℝ | ∃ i,
      ∃ x ∈ (R.mesh.T i).refCell, ∃ y ∈ (R.mesh.T i).refCell,
        dist x y ≤ |t| ∧ v = ‖iteratedFDeriv ℝ q (R.mesh.T i).forward x -
          iteratedFDeriv ℝ q (R.mesh.T i).forward y‖} ≤ ε/2 := by
    apply Real.sSup_le
    · rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
      exact (hlocal i x hx y hy
        (hxy.trans_lt ((ht'.trans_le (min_le_right _ _)).trans_le (hrle i)))).le
    · exact hhalf.le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (fullVolumeModulus_nonnegative R q t)]
  unfold fullVolumeModulus
  linarith [ht'.trans_le (min_le_left _ _)]

namespace PolynomialHistory

theorem shifted_scale_le {a p : ℝ} (ha : 0 < a) (t : ℝ) (m : ℕ) :
    polynomialDyadicScale a (shifted p t m) ≤
      (a*exp₂ t/a^p)*(polynomialDyadicScale a m)^p := by
  have he := exp₂_mono (show -(shifted p t m : ℝ) ≤ t + (-p)*(m : ℝ) by
    linarith [shifted_lower p t m])
  have hap := Real.rpow_pos_of_pos ha p
  rw [scale_power_exp ha,scale_exp]
  calc
    _ ≤ a*exp₂ (t + (-p)*(m : ℝ)) := mul_le_mul_of_nonneg_left he ha.le
    _ = _ := by rw [exp₂_add]; field_simp [hap.ne'] <;> ring

theorem shifted_cofinal {p : ℝ} (hp : 1 < p) (t : ℝ) :
    Tendsto (shifted p t) atTop atTop := by
  obtain ⟨N,_,_,hN⟩ := choose_step (sub_pos.mpr hp) t 0
  apply Filter.tendsto_atTop.mpr
  intro M
  refine eventually_atTop.mpr ⟨N+M,?_⟩
  intro n hn
  have hl : (N : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
  have h := hN.le.trans (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp.le))
  exact (show M ≤ n by omega).trans (shifted_finer h)

/-- At equality p(q−1)=q, shrinking the coarse scale alone gives no
extra power. It is the common modulus that absorbs the entire coefficient. -/
theorem shifted_interpolation_tail {a p C D : ℝ} (ha : 0 < a)
    (hp : 1 < p) (heq : p*((q-1 : ℕ) : ℝ)=(q : ℝ))
    (hC : 0 < C) (t : ℝ) (ω : ℝ → ℝ)
    (h0 : ∀ x, 0 ≤ ω x) (hω : Tendsto ω (𝓝 0) (𝓝 0)) :
    ∀ᶠ m : ℕ in atTop,
      C*(polynomialDyadicScale a (shifted p t m))^(q-1)*
        ω (D*polynomialDyadicScale a (shifted p t m)) ≤ (polynomialDyadicScale a m)^q := by
  let K := a*exp₂ t/a^p
  have hlim : Tendsto (fun m => D*polynomialDyadicScale a (shifted p t m))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      ((polynomialDyadicScale_tendsto_zero a).comp (shifted_cofinal hp t)).const_mul D
  have hsmall : Tendsto (fun m => C*K^(q-1)*ω (D*polynomialDyadicScale a (shifted p t m)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using (hω.comp hlim).const_mul (C*K^(q-1))
  filter_upwards [hsmall.eventually (gt_mem_nhds zero_lt_one)] with m hm
  let δ := polynomialDyadicScale a (shifted p t m)
  let h := polynomialDyadicScale a m
  have hh : 0 < h := polynomialDyadicScale_pos ha m
  have hδ : 0 < δ := polynomialDyadicScale_pos ha _
  have hb : δ ≤ K*h^p := shifted_scale_le ha t m
  have hpow : δ^(q-1) ≤ K^(q-1)*h^q := by
    calc
      _ ≤ (K*h^p)^(q-1) := pow_le_pow_left₀ hδ.le hb _
      _ = _ := by
        rw [mul_pow,← Real.rpow_mul_natCast hh.le,heq,Real.rpow_natCast]
  calc
    C*δ^(q-1)*ω (D*δ) ≤ C*(K^(q-1)*h^q)*ω (D*δ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (h0 _)
    _ = (C*K^(q-1)*ω (D*δ))*h^q := by ring
    _ ≤ 1*h^q := mul_le_mul_of_nonneg_right hm.le (pow_nonneg hh.le _)
    _ = h^q := one_mul _

/-- One simultaneous shifted history with no unpaid initial stage.
The A in the grading bound can already contain all physical scale losses.
C and D are fixed geometry constants, and A is allowed to be arbitrary.
The target comparison uses the actual maximum after metric conversion. -/
theorem critical_reference_clock (R : FixedRealization Ω) (hq : 2 ≤ q)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q)
    {a A C D ρ : ℝ} (ha : 0 < a) (hA : 0 < A) (hC : 0 < C) (hρ : 0 < ρ)
    (M₀ N₀ : ℕ) :
    let p : ℝ := (q : ℝ)/((q : ℝ)-1)
    ∃ (t : ℝ) (M N : ℕ), 0 < t ∧ M₀ ≤ M ∧ 1 ≤ M ∧ N₀ ≤ N ∧
      -log₂ ρ < (p-1)*(M : ℝ) ∧ t ≤ (p-1)*(N : ℝ) ∧
      ∀ J : ℕ,
        let m := coarse N M
        let r := shifted p t ∘ m
        m J ≤ r J ∧ r J + M ≤ r (J+1) ∧
        scale a r J ≤ scale a m J*ρ^(J+1) ∧
        retainedHistoryFloor (scale a r) (scale a m) ρ J = scale a r J ∧
        A*(scale a m J)^p ≤ scale a r J ∧
        C*(scale a r J)^(q-1)*fullVolumeModulus R q (D*scale a r J) ≤
          (scale a m J)^q := by
  let p : ℝ := (q : ℝ)/((q : ℝ)-1)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hden : 0 < (q : ℝ)-1 := by linarith
  have hp : 1 < p := (lt_div_iff₀ hden).mpr (by linarith)
  have hmul : p*((q-1 : ℕ) : ℝ)=(q : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q),Nat.cast_one]
    exact div_mul_cancel₀ _ hden.ne'
  let t : ℝ := 1+max (log₂ (A*a^p/a)) 0
  have ht : 0 < t := by dsimp only [t]; linarith [le_max_right (log₂ (A*a^p/a)) 0]
  have hpay : log₂ (A*a^p/a)+1 ≤ t := by
    dsimp only [t]
    linarith [le_max_left (log₂ (A*a^p/a)) 0]
  obtain ⟨M,hM,hM1,hstep⟩ := choose_step (sub_pos.mpr hp) (-log₂ ρ) M₀
  obtain ⟨T,hT⟩ := eventually_atTop.mp (shifted_interpolation_tail (D := D)
    ha hp hmul hC t (fullVolumeModulus R q) (fullVolumeModulus_nonnegative R q)
      (fullVolumeModulus_tends_zero R reg))
  obtain ⟨N,hN,_,hoff⟩ := choose_step (sub_pos.mpr hp) t (N₀+T)
  refine ⟨t,M,N,ht,hM,hM1,by omega,hstep,hoff.le,?_⟩
  intro J
  let m := coarse N M
  let r := shifted p t ∘ m
  have hNm : N ≤ m J := by dsimp only [m,coarse]; omega
  have hpos : t ≤ (p-1)*(m J : ℝ) := hoff.le.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNm) (sub_nonneg.mpr hp.le))
  have hgap : r J + M ≤ r (J+1) := by
    have hnext : m (J+1)=m J+M := coarse_gap N M J
    have hg := shifted_gap hp.le hpos (show m J ≤ m (J+1) by omega)
    rw [show m (J+1)-m J=M by omega] at hg
    exact hg
  have hbirth (i : ℕ) : -log₂ ρ*((i+1 : ℕ) : ℝ) ≤ (r i : ℝ)-(m i : ℝ) :=
    shifted_birth hoff.le hstep.le i
  have hgrade : A*(scale a m J)^p ≤ scale a r J := by
    apply grading_of_bare_exponents ha hA
    change log₂ (A*a^p/a)+(shifted p t (m J) : ℝ) ≤ p*(m J : ℝ)
    linarith [shifted_upper hpos]
  exact ⟨shifted_finer hpos,hgap,creation_of_excess ha hρ (hbirth J),
    floor_eq_of_excess ha hρ hbirth J,hgrade,hT (m J) (by omega)⟩

end PolynomialHistory
end RitzPk.Completion.Public
