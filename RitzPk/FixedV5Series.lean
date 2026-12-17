import RitzPk.CornerV5Fixed
import Mathlib.Analysis.Calculus.SmoothSeries
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Completion.Inputs
open scoped Classical ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

variable {a : ℕ → ℝ} {f : ℕ → E d → ℝ}

theorem evaluate_graph {v : ℕ → BaireInput Ω}
    (hs : Summable (fun i => a i • v i)) (x : E d) :
    HasSum (fun i => a i * (v i).representative x)
      (BaireInput.representative (∑' i, a i • v i) x) := by
  let T : BaireInput Ω →L[ℝ] ℝ :=
    (BoundedContinuousFunction.evalCLM ℝ x).comp
      ((ContinuousLinearMap.snd ℝ (H01 Ω) (BoundedContinuousFunction (E d) ℝ)).comp
        (continuousInputGraph Ω).subtypeL)
  have h := T.hasSum hs.hasSum
  simp only [map_smul, smul_eq_mul] at h
  exact h

theorem weight_bounds (ha : ∀ i, a i = weight i ∨ a i = 2 * weight i)
    (i : ℕ) : 0 < a i ∧ a i ≤ (1/2:ℝ)^i := by
  have hp : 0 < (1/2:ℝ)^i := by positivity
  rcases ha i with h|h <;> rw [h,weight,pow_succ] <;> constructor <;> linarith

theorem smooth_series (ha : ∀ i, a i = weight i ∨ a i = 2 * weight i)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {C : ℝ}
    (hb : ∀ i k, k ≤ 2 → ∀ x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ C) :
    ContDiff ℝ 2 (fun x => ∑' i, a i * f i x) ∧
    ∀ k : ℕ, k ≤ 2 →
      TendstoUniformly (fun (s : Finset ℕ) x => ∑ i ∈ s, iteratedFDeriv ℝ k (a i • f i) x)
        (iteratedFDeriv ℝ k (fun x => ∑' i, a i * f i x)) atTop := by
  let g := fun i => a i • f i
  let b := fun i : ℕ => (1/2:ℝ)^i*C
  have hg (i) : ContDiff ℝ (↑(2 : ℕ∞)) (g i) :=
    ((hf i).of_le (show (↑(2 : ℕ∞) : ℕ∞ω) ≤ ↑(⊤ : ℕ∞) by exact_mod_cast le_top)).const_smul (a i)
  have hs : Summable b :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right C
  have hm (k i : ℕ) (x : E d) (hk : (k : ℕ∞) ≤ 2) :
      ‖iteratedFDeriv ℝ k (g i) x‖ ≤ b i := by
    have hi := weight_bounds ha i
    unfold g b
    rw [iteratedFDeriv_const_smul_apply ((hf i).contDiffAt.of_le (mod_cast le_top)),
      norm_smul, Real.norm_of_nonneg hi.1.le]
    exact mul_le_mul hi.2 (hb i k (by exact_mod_cast hk) x) (norm_nonneg _) (by positivity)
  refine ⟨contDiff_tsum (v:=fun _ => b) hg (fun _ _ => hs) hm,fun k hk => ?_⟩
  have he := iteratedFDeriv_tsum (v:=fun _ => b) hg (fun _ _ => hs) hm
    (k:=k) (by exact_mod_cast hk)
  change TendstoUniformly _ (iteratedFDeriv ℝ k (fun x => ∑' i, g i x)) _
  rw [he]
  exact tendstoUniformly_tsum hs (fun i x => hm k i x (by exact_mod_cast hk))

end RitzPk.CornerV5
