import RitzPk.Completion.Public.PolynomialPhysicalHistory

/-! Scalar to physical transfer. Both schedules use the same stage number
for the fresh source and the actual family, starting at zero. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter Metric MeasureTheory
open scoped Topology Classical ENNReal Distributions NNReal

variable {d k q start gap : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
  {err : ℝ → ℝ} {H : PersistentHistoryConstants d k} {C : StructuralConstants d B}
  {W : Levels q err start gap} {β : ℝ}

def charge (H : PersistentHistoryConstants d k) (Λ ν : ℝ) : ℝ :=
  Λ*H.coarseUpper^ν / H.minimumPrefactor

theorem charge_pos (H : PersistentHistoryConstants d k) {Λ ν : ℝ} (hΛ : 0 < Λ) :
    0 < charge H Λ ν := div_pos (mul_pos hΛ (Real.rpow_pos_of_pos H.coarseUpper_pos _))
      H.minimumPrefactor_pos

structure Ready (H : PersistentHistoryConstants d k) (β : ℝ) (start gap : ℕ) : Prop where
  small : H.coarseUpper * dyadic start ≤ 1
  separated : H.minimumClockGap ≤ gap
  beta_nonneg : 0 ≤ β
  decay : dyadic gap * β ≤ 1/4

theorem ready_exists (H : PersistentHistoryConstants d k) (hb : 0 ≤ β) (first : ℕ) :
    ∃ start gap, first ≤ start ∧ Ready H β start gap := by
  obtain ⟨n,hn,hs⟩ := exists_admissible_start H.coarseUpper first
  have ht : Tendsto (fun m => dyadic m * β) atTop (𝓝 0) := by
    simpa only [zero_mul] using dyadic_tendsto_zero.mul_const β
  obtain ⟨m,hm,hg⟩ := ((ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))).and
    (eventually_ge_atTop H.minimumClockGap)).exists
  exact ⟨n,m,hn,hs.trans (by norm_num),hg,hb,hm.le⟩

namespace History
variable (T : History Ω C H W β) {Λ ν ell : ℝ}

theorem grading (hΛ : 0 < Λ) (hν : 1 < ν)
    (hpaid : W.Paid (charge H Λ ν) ν H.rho) (J : ℕ) :
    Λ * (T.mesh J).maxDiameter^ν ≤ (T.mesh J).minDiameter := by
  have hp := (T.minimum_pos J).le.trans (T.mesh J).minDiameter_le_maxDiameter
  calc
    _ ≤ Λ * (H.coarseUpper * dyadic (W.m J))^ν :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp (T.actualMaximum J).2
        (zero_le_one.trans hν.le)) hΛ.le
    _ = H.minimumPrefactor * (charge H Λ ν * dyadic (W.m J)^ν) := by
      rw [Real.mul_rpow H.coarseUpper_pos.le (dyadic_pos _).le,charge]
      field_simp [H.minimumPrefactor_pos.ne'] <;> ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hpaid J) H.minimumPrefactor_pos.le).trans (T.minimum J)

theorem fine (S : Ready H β start gap) :
    Tendsto (fun J => (T.mesh J).maxDiameter) atTop (𝓝 0) := by
  have ht := (dyadic_tendsto_zero.comp
    (W.cofinal (H.minimumClockGap_pos.trans_le S.separated))).const_mul H.coarseUpper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using ht) ?_ ?_
  · exact Eventually.of_forall fun J => (T.minimum_pos J).le.trans
      (T.mesh J).minDiameter_le_maxDiameter
  · exact Eventually.of_forall fun J => (T.actualMaximum J).2

theorem logs (S : Ready H β start gap) (hell : 0 < ell) :
    ∃ L : ℝ, 0 < L ∧ ∀ J, logScale ell (T.mesh J).minDiameter ≤ L*(1+(J:ℝ)) := by
  obtain ⟨L,hL,hr⟩ := W.linear
  let a := H.minimumPrefactor * H.rho
  let K := 1+|Real.log (1/a)|+L*Real.log 2+|Real.log (1/H.rho)|
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K+|Real.log ell|,add_pos_of_pos_of_nonneg hk (abs_nonneg _),?_⟩
  intro J
  apply logScale_change_unit _ ell K J (T.minimum_pos J) hell
  have hle : start ≤ W.m J := W.ready.trans (W.m_mono (Nat.zero_le _))
  have hs : (T.mesh J).minDiameter ≤ 1 :=
    (T.mesh J).minDiameter_le_maxDiameter.trans ((T.actualMaximum J).2.trans
      ((mul_le_mul_of_nonneg_left (dyadic_le_of_le hle) H.coarseUpper_pos.le).trans S.small))
  have ha : 0 < a := mul_pos H.minimumPrefactor_pos H.rho_pos
  have hlog := log_diameter_bound (W.r J) J ha H.rho_pos hs (T.weak_minimum J)
  have hj : 0 ≤ (J:ℝ) := Nat.cast_nonneg _
  unfold K
  linarith only [hj,hlog,mul_le_mul_of_nonneg_right (hr J) h2,le_abs_self (Real.log (1/a)),
    mul_nonneg (abs_nonneg (Real.log (1/a))) hj,
    mul_le_mul_of_nonneg_left (le_abs_self (Real.log (1/H.rho))) hj,
    abs_nonneg (Real.log (1/H.rho))]

theorem energy (S : Ready H β start gap) (hd3 : 3 ≤ d) (J : ℕ) :
    ‖H01_gradient (T.domain J) (H01_test _ (T.certificate J).input)‖ ≤
      C.sourceEnergy * (1/2:ℝ)^J := by
  apply energy_norm_finish _ _ (norm_nonneg _) C.sourceEnergy_nonneg J
  have hu : dyadic (W.m J) ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hpow : dyadic (W.m J)^(d-2) ≤ dyadic (gap*J) := by
    have h : dyadic (W.m J)^(d-2) ≤ dyadic (W.m J) := by
      simpa only [pow_one] using pow_le_pow_of_le_one (dyadic_pos _).le hu (by omega : 1 ≤ d-2)
    exact h.trans (dyadic_le_of_le ((Nat.le_add_left _ _).trans (W.lower J)))
  calc
    _ ≤ C.sourceEnergy^2 * dyadic (W.m J)^(d-2)*β^J := T.energySquared J
    _ ≤ C.sourceEnergy^2 * dyadic (gap*J)*β^J := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (sq_nonneg _)) (pow_nonneg S.beta_nonneg _)
    _ = C.sourceEnergy^2 * (dyadic gap*β)^J := by simp only [mul_pow,dyadic,pow_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (dyadic_pos _).le S.beta_nonneg) S.decay J) (sq_nonneg _)

theorem growth (hd : 2 ≤ d) (J : ℕ) :
    C.signal*C.growth^J ≤ ((T.certificate J).output hd).toReal := by
  simpa only [mul_div_cancel_right₀ _ T.reaction_pos.ne'] using
    ((T.certificate J).output_bound hd T.reaction_pos).2

/-- This definition leaves the mesh and source projections transparent.
Only the scalar bound on the logarithm needs a choice. -/
def family (T : History Ω C H W β) (S : Ready H β start gap) (hd : 2 ≤ d)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν)
    (paid : W.Paid (charge H Λ ν) ν H.rho) : StrongFamily B k hd .nonnegative C ell Λ ν := by
  let L := Classical.choose (T.logs S hell)
  have hL : 0 < L := (Classical.choose_spec (T.logs S hell)).1
  have hl : ∀ J, 1 ≤ J → logScale ell (T.mesh J).minDiameter ≤ L*(1+(J:ℝ)) :=
    fun J _ => (Classical.choose_spec (T.logs S hell)).2 J
  exact {
    stage J := .mapped (T.domain J) (T.mesh J)
    inner := T.inner
    source J := (T.certificate J).input
    sourceSupport J := (T.certificate J).support
    supportInside := T.supportInside
    sourceSign _ := T.positive
    sourceUnit J := (T.certificate J).unit
    shape := T.shape
    minimumPos J _ := T.minimum_pos J
    grading J _ := T.grading hΛ hν paid J
    maximumTendsToZero := T.fine S
    logConstant := L
    logConstant_pos := hL
    linearLog := hl
    growth J _ := T.growth hd J
    energy hd3 J _ := T.energy S hd3 J
    allLogPowers := by
      intro p hp
      have h := same_sequence_polylog (γ:=C.growth) (c:=C.signal) (B:=L)
        (hMin:=fun J => (T.mesh J).minDiameter/ell) (inputNorm:=fun _ => 1)
        (outputNorm:=fun J => ((T.certificate J).output hd).toReal)
        C.growth_gt_one C.signal_pos hL (fun _ _ => rfl) hl (fun J _ => T.growth hd J) p hp
      simpa only [logScale,mul_one] using! h.1 }

end History
end RitzPk.Completion.Public.PolynomialHistory
