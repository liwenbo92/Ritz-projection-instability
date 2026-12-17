import RitzPk.SparseV5Bounds

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.SuppliedCofinal
open Filter Set AvailableScales SuppliedNormalized SuppliedInsertion
open RitzMain.Analysis.Sobolev
open scoped Topology Distributions ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

set_option maxHeartbeats 1300000 in
theorem sparse_fixed (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B) :
    ∃ P : InsertionConstants, ∀ Λ ν a r : ℝ, 0 < Λ → 1 < ν → 0 < a → 1 ≤ r → r < ν →
      ∃ δ : ℝ, 0 < δ ∧ r + δ*(-Real.log P.rho) < ν ∧
      ∀ᶠ m : ℕ in atTop,
        let H := (B.mesh m).maxDiameter
        let n := ⌊δ*Real.log (1/H)⌋₊
        let p := r+δ*(-Real.log P.rho)
        Λ*H^ν ≤ (B.mesh m).minDiameter → a*H^r ≤ hostSize B N m →
        ∃ Y : Insertion B N k P m n,
          let μ := Y.replacement.mesh.minDiameter
          let c := P.signal/P.reaction
          let y := (Y.certificate.output hd).toReal
          1 ≤ n ∧ tsupport (Y.certificate.input : E d → ℝ) ⊆
            interior (((B.mesh m).T (N.host m)).cell) ∧
          Λ*H^ν ≤ μ ∧ Λ*Y.replacement.mesh.maxDiameter^ν ≤ μ ∧
          c/P.gamma*(Λ/μ)^(δ*Real.log P.gamma/ν) ≤ y ∧
          (a*H^r ≤ (B.mesh m).minDiameter →
            P.alpha*a*H^p ≤ μ ∧ c/P.gamma*(P.alpha*a/μ)^(δ*Real.log P.gamma/p) ≤ y) ∧
          (3 ≤ d → ‖H01_gradient (B.domain m) (H01_test _ Y.certificate.input)‖ ≤
            P.energy*(1/2:ℝ)^n) := by
  obtain ⟨⟨Q,loc⟩⟩ := normalizedInsertionBankWithLocality_exists hd k hk B N
  let P := Q.constants
  refine ⟨P,?_⟩
  intro Λ ν a r hΛ hν ha hr hrν
  obtain ⟨δ,hδ,hpν,hgate⟩ := margin P hrν
  let p := r+δ*(-Real.log P.rho)
  have hb := neg_pos.mpr (Real.log_neg P.rho_pos P.rho_lt_one)
  have hpr := lt_add_of_pos_right r (mul_pos hδ hb)
  have hp : 0 < p := (zero_lt_one.trans_le hr).trans hpr
  have hdiff : 0 < ν-p := sub_pos.mpr hpν
  have hα := P.alpha_pos
  have ht := SuppliedScale.time_tendsto one_pos
    (fun i => (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (B.mesh i)).2) B.fine
  have he : Tendsto (fun i => Λ*(B.mesh i).maxDiameter^(ν-p)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.zero_rpow hdiff.ne',mul_zero] using
      ((Real.continuousAt_rpow_const 0 _ (Or.inr hdiff.le)).tendsto.comp B.fine).const_mul Λ
  refine ⟨δ,hδ,hpν,?_⟩
  filter_upwards [eventually_ge_atTop Q.onset,he.eventually (gt_mem_nhds (mul_pos hα ha)),
    (ht.const_mul_atTop hδ).eventually (eventually_ge_atTop 1),
    B.fine.eventually (gt_mem_nhds one_pos)] with m hm hm' hn hsmall
  let H := (B.mesh m).maxDiameter
  let t := Real.log (1/H)
  let n := ⌊δ*t⌋₊
  change 1 ≤ δ*t at hn
  have hH : 0 < H := (Geometry.FixedChart.diameters_pos (by omega) (B.mesh m)).2
  have hnn := Nat.floor_le (le_trans zero_le_one hn)
  have ht' : 0 ≤ t := nonneg_of_mul_nonneg_right (zero_le_one.trans hn) hδ
  let Y := Q.insert m hm n
  intro _ _ _ hμ hs
  have hy : P.signal/P.reaction * P.gamma^n ≤ (Y.certificate.output hd).toReal := by
    rw [div_mul_eq_mul_div]
    exact (Y.certificate.output_bound hd P.reaction_pos).2
  have hlow := hostFloor P hH hnn ha hs
  have hmin : Λ*H^ν ≤ Y.replacement.mesh.minDiameter := by
    apply (le_min hμ _).trans Y.minimum
    apply le_trans _ hlow
    change Λ * H^(ν-p) < P.alpha*a at hm'
    convert mul_le_mul_of_nonneg_right hm'.le (Real.rpow_nonneg hH.le p) using 1
    rw [mul_assoc,← Real.rpow_add hH,sub_add_cancel]
  have hv := zero_lt_one.trans hν
  refine ⟨Y,(Nat.le_floor (by simpa using hn : ((1:ℕ):ℝ) ≤ δ*t)),(loc m hm n).input_support,hmin,?_,
    signalFloor hH (Nat.lt_floor_add_one (δ*t)) hδ P.gamma_gt_one (div_pos P.signal_pos P.reaction_pos) hy hΛ hv hmin,?_,?_⟩
  · have hnew := (Geometry.FixedChart.diameters_pos (by omega : 0 < d) Y.replacement.mesh).2
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hnew.le Y.replacement.maximumUpper hv.le) hΛ.le).trans hmin
  · intro hstrong
    have hle : P.alpha*a*H^p ≤ Y.replacement.mesh.minDiameter := by
      apply (le_min _ hlow).trans Y.minimum
      rw [mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) P.alpha_le_one).trans
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hH hsmall.le hpr.le)
          ha.le).trans hstrong)
    exact ⟨hle,signalFloor hH (Nat.lt_floor_add_one (δ*t)) hδ P.gamma_gt_one (div_pos P.signal_pos P.reaction_pos) hy (mul_pos hα ha) hp hle⟩
  · intro hd3
    have h0 : 0 ≤ log₂ (1/H) := div_nonneg ht' log_two_pos.le
    have hg : (max (log₂ (P.normBase^2)) 0+2)*(n:ℝ) ≤ log₂ (1/H) := by
      have hc := add_nonneg (le_max_right (log₂ (P.normBase^2)) 0) (by norm_num : (0:ℝ) ≤ 2)
      apply (mul_le_mul_of_nonneg_left hnn hc).trans
      rw [← mul_assoc]
      convert mul_le_mul_of_nonneg_right hgate ht' using 1
      unfold log₂ t
      ring
    simpa only [one_pow,mul_one,Real.sqrt_sq Q.constants.energy_pos.le] using
      (energy_decay hd3 Y one_pos h0 hg)

end RitzPk.Completion.Public.SuppliedCofinal
