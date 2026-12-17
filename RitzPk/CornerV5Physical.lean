import RitzPk.CornerV5Chain
import RitzPk.Completion.Public.ExactAffineExplicit
import RitzPk.Completion.Geometry.HostCanonicalRepresentatives
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Completion
open scoped Classical ENNReal Distributions
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  (hd : 2 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (E d))) (M : BoundaryFittedMesh Ω)
local notation "F" => simplicialFullPk Ω 1 M.complex

theorem rep_exists (v : F) (h : Bornology.IsBounded (Ω : Set (E d))) :
    ∃ g : E d → ℝ, Continuous g ∧ (H01_value Ω v.val : E d → ℝ) =ᵐ[volume] g := by
  obtain ⟨_,g,_,hg,_,_,he,_⟩ := Geometry.Host.exists_fullPk_compactRepresentative M h v
  exact ⟨g,hg.continuous,he⟩

def rep (v : F) := (rep_exists M v hΩ).choose

theorem terminal (v : F) (f : TestFunction Ω ℝ ⊤) (x : E d) (hx : f x = 0) :
    ENNReal.ofReal |rep hΩ M v x| ≤ physicalEssentialSup Ω (H01_test Ω f - v.val) := by
  let u := H01_test Ω f - v.val
  let B := physicalEssentialSup Ω u
  by_cases h : B = ⊤
  · exact le_top.trans_eq h.symm
  have ht := H01_ambient_bound_of_essentialSup_le Ω u (M:=B.toReal)
    ENNReal.toReal_nonneg (ENNReal.ofReal_toReal h).ge
  have hg : Continuous (rep hΩ M v) ∧
      (H01_value Ω v.val : E d → ℝ) =ᵐ[volume] rep hΩ M v := (rep_exists M v hΩ).choose_spec
  have ha : ∀ᵐ y ∂(volume : Measure (E d)), y ∈ (univ : Set (E d)) →
      ‖f y - rep hΩ M v y‖ ≤ B.toReal := by
    filter_upwards [ht,hg.2,testPairLinear_value_ae Ω f,
      Lp.coeFn_sub (H01_value Ω (H01_test Ω f)) (H01_value Ω v.val)] with y hy hy' hf he _
    change H01_value Ω (H01_test Ω f) y = f y at hf
    unfold u at hy
    rw [map_sub,he,Pi.sub_apply,hf,hy'] at hy
    exact hy
  have hle := continuous_norm_le_on_closure_of_ae_le_on_open _ (f.continuous.sub hg.1)
    isOpen_univ B.toReal ha (subset_closure (mem_univ x))
  simp only [Pi.sub_apply,hx,zero_sub,norm_neg,Real.norm_eq_abs] at hle
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal h)

theorem minimum (v w : F) (he : H01_dirichlet Ω v.val w.val =
    H01_dirichlet Ω v.val v.val) :
    H01_dirichlet Ω v.val v.val ≤ H01_dirichlet Ω w.val w.val := by
  unfold H01_dirichlet at *
  have h := real_inner_self_nonneg (x:=H01_gradient Ω v.val - H01_gradient Ω w.val)
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm (H01_gradient Ω w.val)
    (H01_gradient Ω v.val)] at h
  rw [real_inner_comm] at he
  linarith

end RitzPk.CornerV5
