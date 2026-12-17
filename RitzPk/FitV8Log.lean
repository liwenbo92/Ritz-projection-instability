import RitzPk.FitV8Supply
noncomputable section
set_option autoImplicit false
namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Set Filter Metric MeasureTheory
open scoped Topology Distributions ENNReal

variable {d : ℕ} {O : TopologicalSpace.Opens (E d)}

theorem subpower_of_log {h H : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hpos : ∀ m, 0 < h m ∧ 0 < H m)
    (hup : ∀ᶠ m in atTop, H m ≤ b * dyadic m)
    (hlog : Tendsto (fun m => Real.log (1 / h m) / Real.log 2 / (m:ℝ)) atTop (𝓝 1)) :
    ∀ p : ℝ, 1 < p → ∃ a : ℝ, 0 < a ∧ ∀ᶠ m in atTop, a * (H m)^p ≤ h m := by
  intro p hp
  refine ⟨(b^p)⁻¹,by positivity,?_⟩
  filter_upwards [hup,hlog.eventually (gt_mem_nhds hp),eventually_ge_atTop 1]
    with m hm ht h1
  have hm' : (0:ℝ) < m := by exact_mod_cast h1
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlt := (div_lt_iff₀ h₂).mp ((div_lt_iff₀ hm').mp ht)
  rw [one_div, Real.log_inv] at hlt
  have hpow : dyadic m ^ p ≤ h m := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (dyadic_pos m) p) (hpos m).1).mp
    rw [Real.log_rpow (dyadic_pos m), dyadic,Real.log_pow,one_div,Real.log_inv]
    linarith
  calc
    _ ≤ (b^p)⁻¹ * (b * dyadic m)^p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hpos m).2.le hm (by linarith)) (by positivity)
    _ = dyadic m ^ p := by
      rw [Real.mul_rpow hb.le (dyadic_pos m).le,inv_mul_cancel_left₀ (by positivity)]
    _ ≤ _ := hpow

structure Background (O : TopologicalSpace.Opens (E d)) where
  ambient : TopologicalSpace.Opens (E d)
  bounded : Bornology.IsBounded (ambient : Set (E d))
  domain : ℕ → TopologicalSpace.Opens (E d)
  mesh : ∀ m, MappedMesh (domain m)
  inside : ∀ᶠ m in atTop, domain m ≤ ambient
  exhaustive : ∀ K : Set (E d), IsCompact K → K ⊆ (O : Set (E d)) →
    ∀ᶠ m in atTop, K ⊆ (domain m : Set (E d))
  reference : AffineBasis (Fin (d+1)) ℝ (E d)
  q : ℕ
  q_pos : 1 ≤ q
  κ : ℝ
  κ_pos : 0 < κ
  C : ℕ → ℝ
  polynomial : ∀ᶠ m in atTop, ReferenceLevel (mesh m) reference κ q C
  ell : ℝ
  ell_pos : 0 < ell
  (lower upper : ℝ)
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  sizes : ∀ᶠ m in atTop,
    lower * ell * dyadic m ≤ (mesh m).maxDiameter ∧
      (mesh m).maxDiameter ≤ upper * ell * dyadic m
  logarithm : Tendsto (fun m => Real.log (1 / (mesh m).minDiameter) / Real.log 2 / (m:ℝ))
    atTop (𝓝 1)

def Background.supply (S : Background O) (hd : 2 ≤ d) : OnReference O :=
  ⟨S.ambient,S.bounded,S.domain,S.mesh,S.inside,S.exhaustive,S.reference,S.q,S.q_pos,
    S.κ,S.κ_pos,S.C,S.polynomial,S.ell,S.ell_pos,S.lower,S.upper,S.lower_pos,S.upper_pos,S.sizes,
    subpower_of_log (mul_pos S.upper_pos S.ell_pos)
      (fun m => Geometry.FixedChart.diameters_pos (by omega) (S.mesh m))
      (S.sizes.mono fun _ h => h.2) S.logarithm⟩

end RitzPk.RawSupply
