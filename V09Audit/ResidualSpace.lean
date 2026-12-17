import V09Audit.NormalResidual
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar.Material
open RitzPk.BandPerturb

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

local instance residualAdd (W : Submodule ℝ (TenControl k)) : AddCommGroup W :=
  Submodule.addCommGroup (R:=ℝ) (M:=TenControl k) (module_M:=inferInstance) W

/-- The exact normal-energy norm on an admissible residual subspace. -/
abbrev normalCore (hk : 0 < k) (hp : Positive alpha p) (W : Submodule ℝ (TenControl k))
    (hW : ∀ r : W, Residual r.val) : InnerProductSpace.Core ℝ W where
  inner r s := normalAction alpha p r.val s.val
  conj_inner_symm r s := normalAction_symm k alpha p s.val r.val
  re_inner_nonneg r := normalAction_psd k alpha p r.val
  add_left r s t := by
    change normalAction alpha p (r.val+s.val) t.val = _
    rw [map_add,LinearMap.add_apply]
  smul_left r s c := by
    change normalAction alpha p (c • r.val) s.val = _
    rw [map_smul,LinearMap.smul_apply]
    rfl
  definite r h := by
    by_contra hr
    have hne : r.val ≠ 0 := fun he => hr (Subtype.ext he)
    exact (normalAction_pos hk hp r.val (fun e => (hW r e).1) hne).ne' h

theorem normalCore_norm (hk : 0 < k) (hp : Positive alpha p) (W : Submodule ℝ (TenControl k))
    (hW : ∀ r : W, Residual r.val) :
    letI := InnerProductSpace.Core.toNormedAddCommGroup (cd := normalCore hk hp W hW)
    letI := InnerProductSpace.ofCore (normalCore hk hp W hW).toCore
    ∀ r : W, normalAction alpha p r.val r.val = ‖r‖^2 := by
  letI := InnerProductSpace.Core.toNormedAddCommGroup (cd := normalCore hk hp W hW)
  letI := InnerProductSpace.ofCore (normalCore hk hp W hW).toCore
  exact fun r => real_inner_self_eq_norm_sq r

end RitzPk.Completion.Planar.Material
