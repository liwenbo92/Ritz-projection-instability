import V09Audit.CellIntegral
import RitzPk.Completion.Planar.VelocityTrialEnergy

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar.Material
open RitzMain.Analysis.Sobolev RitzPk.PlanarGeometry
variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def normalAction (alpha : ℝ) (p : Parameters) : RealAction (Fin 4 → SourceMidpointControl k) :=
  ∑ e, pullAction (sourceMidpointLeadingAction k (literalCollarEdge p e)
    (literalCollarDisplacement alpha p e) (cutWeight alpha p.eta) e) (LinearMap.proj e)

def Residual (u : Fin 4 → SourceMidpointControl k) : Prop :=
  ∀ e, (u e).1 = 0 ∧ (sourceRefinedRecovered (u e).2).top = 0

theorem normalAction_diag (alpha : ℝ) (p : Parameters) (u : Fin 4 → SourceMidpointControl k) :
    normalAction alpha p u u = ∑ e, sourceMidpointLeadingEnergy (literalCollarEdge p e)
      (literalCollarDisplacement alpha p e) (cutWeight alpha p.eta) e
      (u e).1 (sourceRefinedRecovered (u e).2) := by
  simp only [normalAction,LinearMap.sum_apply,pullAction_apply,LinearMap.proj_apply,
    sourceMidpointLeadingAction_diagonal]

theorem normalAction_symm (k : ℕ) (alpha : ℝ) (p : Parameters) :
    actionSymmetric (normalAction (k := k) alpha p) := by
  intro u v
  simp only [normalAction,LinearMap.sum_apply,pullAction_apply]
  exact Finset.sum_congr rfl fun e _ => sourceMidpointLeadingAction_symmetric _ _ _ e _ _

theorem normalAction_psd (k : ℕ) (alpha : ℝ) (p : Parameters) :
    actionPSD (normalAction (k := k) alpha p) := by
  intro u
  rw [normalAction_diag]
  exact Finset.sum_nonneg fun _ _ => sourceMidpointLeadingEnergy_nonnegative _ _ _ _ _ _

theorem normalAction_pos (hk : 0 < k) (hp : Positive alpha p)
    (u : Fin 4 → SourceMidpointControl k) (hu : ∀ e, (u e).1 = 0) (hne : u ≠ 0) :
    0 < normalAction alpha p u u := by
  obtain ⟨e,he⟩ : ∃ e, u e ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  rw [normalAction_diag]
  apply Finset.sum_pos' (fun _ _ => sourceMidpointLeadingEnergy_nonnegative _ _ _ _ _ _)
  refine ⟨e,Finset.mem_univ _,?_⟩
  have H := sourceMidpointControlAction_positive hk _ _ (literalCollar_cross_nonzero hp e)
    (cutWeight alpha p.eta) e _ he
  rw [sourceMidpointControlAction_diagonal,(coefficientSq_eq_zero_iff _).mpr (hu e),add_zero] at H
  exact H

def normalTop (k : ℕ) : sourceRefinedSubmodule k →ₗ[ℝ] Polynomial ℝ where
  toFun v := (sourceRefinedRecovered v).top
  map_add' v w := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_add]
    simp only [RitzPk.Strip.RefinedField.top,RitzPk.Strip.readLine_eval]
    rfl
  map_smul' c v := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_smul]
    simp only [RitzPk.Strip.RefinedField.top,RitzPk.Strip.readLine_eval]
    rfl

theorem normalAction_minimum (hk : 0 < k) (hp : Positive alpha p)
    (x v : PlanarState k alpha) (c : ℝ) (u : Fin 4 → SourceMidpointControl k)
    (hx : ∀ e, (u e).1 = literalCollarTrace hk x e)
    (hv : ∀ e, (sourceRefinedRecovered (u e).2).top = linePolynomialOf (velocityLiteralEdge hk v c e)) :
    velocityCollarMinimumTotal hk p x v c ≤ normalAction alpha p u u := by
  rw [normalAction_diag]
  apply Finset.sum_le_sum
  intro e _
  rw [hx e]
  exact sourceMidpointLeadingEnergy_minimum hk _ _ (literalCollar_cross_nonzero hp e)
    _ e _ _ _ (hv e)

theorem normalAction_pythagoras (hk : 0 < k) (hp : Positive alpha p)
    (x v : PlanarState k alpha) (c : ℝ) (u r : Fin 4 → SourceMidpointControl k)
    (hx : ∀ e, (u e).1 = literalCollarTrace hk x e)
    (hv : ∀ e, (sourceRefinedRecovered (u e).2).top = linePolynomialOf (velocityLiteralEdge hk v c e))
    (hu : normalAction alpha p u u = velocityCollarMinimumTotal hk p x v c)
    (hr : Residual r) :
    normalAction alpha p (u+r) (u+r) =
      velocityCollarMinimumTotal hk p x v c + normalAction alpha p r r := by
  have hortho : normalAction alpha p u r = 0 := by
    apply variation_linear_zero (normalAction_psd k alpha p r)
    intro t
    have hmin : velocityCollarMinimumTotal hk p x v c ≤
        normalAction alpha p (u+t • r) (u+t • r) := by
      apply normalAction_minimum hk hp
      · intro e
        change (u e).1 + t • (r e).1 = _
        rw [(hr e).1,smul_zero,add_zero,hx]
      intro e
      change normalTop k ((u e).2 + t • (r e).2) = _
      rw [map_add,map_smul,show normalTop k (r e).2 = 0 from (hr e).2,smul_zero,add_zero]
      exact hv e
    rw [action_expand _ (normalAction_symm k alpha p),hu] at hmin
    linarith
  have H := action_expand _ (normalAction_symm k alpha p) u r 1
  simpa only [one_smul,hu,hortho,mul_zero,add_zero,one_pow,one_mul] using H

end RitzPk.Completion.Planar.Material
