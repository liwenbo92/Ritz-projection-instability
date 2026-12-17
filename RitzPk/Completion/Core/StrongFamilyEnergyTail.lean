import RitzPk.Completion.Core.PhysicalFamilies
import RitzMain.Realization.ScaleSelection

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Filter
open scoped Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {sign : SourceSign} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}

/-- All geometric, source-growth and support constants are unchanged. -/
def StructuralConstants.unitEnergy (C : StructuralConstants d Ω) :
    StructuralConstants d Ω :=
  { C with sourceEnergy := 1, sourceEnergy_nonneg := by norm_num }

theorem finiteTail_tendsto (N : ℕ) : Tendsto (fun J : ℕ => J+N) atTop atTop := by
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop j] with J hJ
  exact hJ.trans (Nat.le_add_right _ _)

/-- The actual old coefficient can always be absorbed by one finite
tail. This choice requires no bounded-domain or dimension hypothesis. -/
theorem StructuralConstants.exists_unitEnergy_tail (C : StructuralConstants d Ω) :
    ∃ N : ℕ, C.sourceEnergy*(1/2 : ℝ)^N ≤ 1 := by
  have ht : Tendsto (fun N => C.sourceEnergy*(1/2 : ℝ)^N) atTop (𝓝 0) := by
    simpa only [dyadic,mul_zero] using dyadic_tendsto_zero.const_mul C.sourceEnergy
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))).exists
  exact ⟨N,hN.le⟩

namespace StrongFamily

/-- Keep every actual stage/source at a fixed cofinal tail. A stronger
energy bound is proved from the old decay, not inserted by rebasing. -/
def unitEnergyTail (F : StrongFamily Ω k hd sign C ell Λ ν)
    (N : ℕ) (hN : C.sourceEnergy*(1/2 : ℝ)^N ≤ 1) :
    StrongFamily Ω k hd sign C.unitEnergy ell Λ ν where
  stage J := F.stage (J+N)
  inner J := F.inner (J+N)
  source J := F.source (J+N)
  sourceSupport J := F.sourceSupport (J+N)
  supportInside J := F.supportInside (J+N)
  sourceSign h J := F.sourceSign h (J+N)
  sourceUnit J := F.sourceUnit (J+N)
  shape J := F.shape (J+N)
  minimumPos J hJ := F.minimumPos (J+N) (by omega)
  grading J hJ := F.grading (J+N) (by omega)
  maximumTendsToZero := F.maximumTendsToZero.comp (finiteTail_tendsto N)
  logConstant := F.logConstant*(1+(N : ℝ))
  logConstant_pos := mul_pos F.logConstant_pos (by positivity)
  linearLog := by
    intro J hJ
    calc
      logScale ell (F.stage (J+N)).minimum ≤
          F.logConstant*(1+((J+N : ℕ) : ℝ)) := F.linearLog (J+N) (by omega)
      _ ≤ F.logConstant*((1+(N : ℝ))*(1+(J : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ F.logConstant_pos.le
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg J : (0 : ℝ)≤J)
          (Nat.cast_nonneg N : (0 : ℝ)≤N)]
      _ = (F.logConstant*(1+(N : ℝ)))*(1+(J : ℝ)) := by ring
  growth := by
    intro J hJ
    apply le_trans _ (F.growth (J+N) (by omega))
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ C.growth_gt_one.le (Nat.le_add_right J N)) C.signal_pos.le
  energy := by
    intro hd3 J hJ
    calc
      ‖H01_gradient (F.stage (J+N)).trial.D (H01_test _ (F.source (J+N)))‖ ≤
          C.sourceEnergy*(1/2 : ℝ)^(J+N) := F.energy hd3 (J+N) (by omega)
      _ = (C.sourceEnergy*(1/2 : ℝ)^N)*(1/2 : ℝ)^J := by rw [pow_add]; ring
      _ ≤ 1*(1/2 : ℝ)^J := mul_le_mul_of_nonneg_right hN (by positivity)
  allLogPowers p hp := (F.allLogPowers p hp).comp (finiteTail_tendsto N)

end StrongFamily
end RitzPk.Completion
