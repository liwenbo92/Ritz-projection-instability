import RitzPk.Completion.Planar.Controls

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev

variable {k : ℕ} {alpha : ℝ}

def shortScale (u : ℝ) : Module.End ℝ (PlanarState k alpha) where
  toFun x := (x.1,x.2.1,x.2.2.1,Real.sqrt u • x.2.2.2)
  map_add' x y := by simp [smul_add]
  map_smul' r x := by simp [smul_smul,mul_comm]

def shortScaleInv (u : ℝ) : Module.End ℝ (PlanarState k alpha) where
  toFun x := (x.1,x.2.1,x.2.2.1,(Real.sqrt u)⁻¹ • x.2.2.2)
  map_add' x y := by simp [smul_add]
  map_smul' r x := by simp [smul_smul,mul_comm]

theorem shortScale_inverse (u : ℝ) (hu : 0 < u) (x : PlanarState k alpha) :
    shortScale u (shortScaleInv u x) = x ∧ shortScaleInv u (shortScale u x) = x := by
  have hs : Real.sqrt u ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hu)
  constructor <;> simp [shortScale,shortScaleInv,smul_smul,hs]

end RitzPk.Completion.Planar
