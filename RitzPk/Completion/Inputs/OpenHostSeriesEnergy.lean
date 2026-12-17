import RitzPk.Completion.Core.PhysicalFamilies
import RitzPk.Completion.Inputs.OpenHostSeriesBase

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal Distributions Topology BigOperators
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace OpenHostSources
variable (F : OpenHostSources Ω)

theorem input_pairing_local (a : ℕ → ℝ)
    (hs : Summable (fun i => a i • H01_test Ω (F.source i)))
    (j : ℕ) (z : H01 (F.host j)) :
    H01_dirichlet Ω (F.input a) (H01_inclusion (F.inside j) z) =
      a j * H01_dirichlet Ω (H01_test Ω (F.source j))
        (H01_inclusion (F.inside j) z) := by
  rw [← dirichletFunctional_apply]
  unfold input fixedSeries
  rw [ContinuousLinearMap.map_tsum _ hs]
  simp only [map_smul, smul_eq_mul, dirichletFunctional_apply]
  apply tsum_eq_single j
  intro i hij
  rw [F.cross_local_dual i j hij z, mul_zero]

theorem input_pairing_source (a : ℕ → ℝ)
    (hs : Summable (fun i => a i • H01_test Ω (F.source i))) (j : ℕ) :
    H01_dirichlet Ω (F.input a) (H01_test Ω (F.source j)) =
      a j * H01_dirichlet Ω (H01_test Ω (F.source j))
        (H01_test Ω (F.source j)) :=
  fixedSeries_pairing Ω _ _ a hs F.cross_sources j

/-- Exact sum of squared gradient norms. The numerical energy budget
is applied only after this identity; no cross-term bound is substituted. -/
theorem input_energy_hasSum (a : ℕ → ℝ)
    (hs : Summable (fun j => a j • H01_test Ω (F.source j))) :
    HasSum (fun j : ℕ => (a j)^2 *
      ‖H01_gradient Ω (H01_test Ω (F.source j))‖^2)
      (‖H01_gradient Ω (F.input a)‖^2) := by
  have hterm (j : ℕ) :
      dirichletFunctional Ω (F.input a) (a j • H01_test Ω (F.source j)) =
        (a j)^2 * ‖H01_gradient Ω (H01_test Ω (F.source j))‖^2 := by
    rw [map_smul, smul_eq_mul, dirichletFunctional_apply]
    have hsymm : H01_dirichlet Ω (H01_test Ω (F.source j)) (F.input a) =
        H01_dirichlet Ω (F.input a) (H01_test Ω (F.source j)) :=
      real_inner_comm _ _
    rw [hsymm, F.input_pairing_source a hs j,
      H01_dirichlet_self_eq_norm_gradient_sq]
    ring
  have hsum := (dirichletFunctional Ω (F.input a)).hasSum hs.hasSum
  change HasSum (fun j => dirichletFunctional Ω (F.input a)
      (a j • H01_test Ω (F.source j)))
      (dirichletFunctional Ω (F.input a) (F.input a)) at hsum
  simpa only [hterm, dirichletFunctional_apply,
    H01_dirichlet_self_eq_norm_gradient_sq] using hsum

/-- A weighted square budget is independent of the enumeration order. -/
theorem input_energy_le_weighted_budget (a e : ℕ → ℝ)
    (hs : Summable (fun j => a j • H01_test Ω (F.source j)))
    (he : Summable (fun j => (a j)^2 * (e j)^2))
    (henergy : ∀ j, ‖H01_gradient Ω (H01_test Ω (F.source j))‖ ≤ e j) :
    ‖H01_gradient Ω (F.input a)‖^2 ≤ ∑' j, (a j)^2 * (e j)^2 := by
  have hsum := F.input_energy_hasSum a hs
  rw [← hsum.tsum_eq]
  apply Summable.tsum_le_tsum _ hsum.summable he
  intro j
  have he0 : 0 ≤ e j := (norm_nonneg _).trans (henergy j)
  exact mul_le_mul_of_nonneg_left
    ((sq_le_sq₀ (norm_nonneg _) he0).mpr (henergy j)) (sq_nonneg _)

/-- The unweighted square budget is useful for one common input whose
coefficients are in [0,1]. Both norm and squared-norm bounds stay explicit. -/
theorem input_energy_le_budget (a e : ℕ → ℝ)
    (hs : Summable (fun j => a j • H01_test Ω (F.source j)))
    (ha : ∀ j, |a j| ≤ 1) (he : Summable (fun j => (e j)^2))
    (henergy : ∀ j, ‖H01_gradient Ω (H01_test Ω (F.source j))‖ ≤ e j) :
    ‖H01_gradient Ω (F.input a)‖^2 ≤ ∑' j, (e j)^2 := by
  have hsum := F.input_energy_hasSum a hs
  rw [← hsum.tsum_eq]
  apply Summable.tsum_le_tsum _ hsum.summable he
  intro j
  have ha2 : (a j)^2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      (sq_le_sq₀ (abs_nonneg (a j)) (show (0 : ℝ) ≤ 1 by norm_num)).mpr (ha j)
  have he0 : 0 ≤ e j := (norm_nonneg _).trans (henergy j)
  calc
    (a j)^2 * ‖H01_gradient Ω (H01_test Ω (F.source j))‖^2 ≤
        1 * ‖H01_gradient Ω (H01_test Ω (F.source j))‖^2 :=
      mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
    _ ≤ (e j)^2 := by
      rw [one_mul]
      exact (sq_le_sq₀ (norm_nonneg _) he0).mpr (henergy j)

theorem input_gradient_le (a e : ℕ → ℝ)
    (hs : Summable (fun j => a j • H01_test Ω (F.source j)))
    (ha : ∀ j, |a j| ≤ 1) (he : Summable (fun j => (e j)^2))
    (henergy : ∀ j, ‖H01_gradient Ω (H01_test Ω (F.source j))‖ ≤ e j)
    (ε : ℝ) (hε : 0 ≤ ε) (hbudget : (∑' j, (e j)^2) ≤ ε^2) :
    ‖H01_gradient Ω (F.input a)‖ ≤ ε :=
  (sq_le_sq₀ (norm_nonneg _) hε).mp
    ((F.input_energy_le_budget a e hs ha he henergy).trans hbudget)

/-- One actual physical stage may test any selected catalogue entry.
Its degree need not be the degree of another entry. The signal and full
reaction are certified anew on this exact stage. -/
theorem input_current_stage_growth {k : ℕ} (hd : 2 ≤ d)
    (a : ℕ → ℝ)
    (hs : Summable (fun i => a i • H01_test Ω (F.source i)))
    (j : ℕ) (haj : 0 ≤ a j)
    (T : PhysicalStage d k) (hT : T.trial.D ≤ Ω) (z : H01 (F.host j))
    (hz : H01_inclusion (F.inside j) z ∈ T.ambientSpace Ω hT)
    (C A : ℝ) (hC : 0 < C)
    (hreact : ∀ v : T.ambientSpace Ω hT,
      |H01_dirichlet Ω v (H01_inclusion (F.inside j) z)| ≤
        C * (physicalEssentialSup Ω v).toReal)
    (hsignal : A ≤ |H01_dirichlet Ω (H01_test Ω (F.source j))
      (H01_inclusion (F.inside j) z)|) :
    physicalEssentialSup Ω (T.ambientOperator Ω hT hd (F.input a)) ≠ ⊤ ∧
      (a j * A) / C ≤
        (physicalEssentialSup Ω (T.ambientOperator Ω hT hd (F.input a))).toReal := by
  apply reaction_lower_bound Ω (T.ambientSpace Ω hT)
    (T.ambientOperator Ω hT hd)
    (T.trial.ambientRitz_mem Ω hT hd)
    (T.trial.ambientRitz_variational Ω hT hd)
    (T.trial.ambientSupFinite Ω hT) ⟨H01_inclusion (F.inside j) z, hz⟩ hC hreact
  change a j * A ≤ |H01_dirichlet Ω (F.input a) (H01_inclusion (F.inside j) z)|
  rw [F.input_pairing_local a hs j z, abs_mul, abs_of_nonneg haj]
  exact mul_le_mul_of_nonneg_left hsignal haj

end OpenHostSources
end RitzPk.Completion.Inputs
