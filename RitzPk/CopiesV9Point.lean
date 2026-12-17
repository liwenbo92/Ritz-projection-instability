import RitzPk.CopiesV9Hessian
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.PlanarV5.Copies
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric InnerProductSpace
open scoped Classical ENNReal Topology Distributions ContDiff
local notation "V" => E 2
open Completion
variable {Ω : TopologicalSpace.Opens V} {G : PhysicalFrameGeometry 2}

theorem point (φ : TestFunction G.parent ℝ ⊤) (J : ℕ) (u : Word (Fin G.count) J)
    {x : V} (hx : x ∈ closure (G.parent : Set V)) :
    all φ J (wordMap G.child J u x) = φ x := by
  rw [all,profileTestLinear_apply,profileSum,Finset.sum_eq_single u]
  · simp [wordWeight]
  · intro w _ hw
    have h : wordMap G.child J u x ∉ tsupport (G.wordProfile φ J w : V → ℝ) := by
      intro h
      exact Set.disjoint_left.mp (G.word_closed_disjoint J hw)
        (G.wordProfile_support φ J w h) ⟨_,hx,rfl⟩
    rw [image_eq_zero_of_notMem_tsupport h,mul_zero]
  simp

theorem positive (φ : TestFunction G.parent ℝ ⊤) (hφ : ∀ z, 0 ≤ φ z) (J : ℕ) (x : V) :
    0 ≤ all φ J x := by
  rw [all,profileTestLinear_apply,profileSum]
  apply Finset.sum_nonneg
  intro w _
  simp only [wordWeight,Finset.prod_const_one,one_mul]
  exact hφ (wordInvMap G.child J w x)

variable {s : ℝ} (t : V)

def Placed (φ : TestFunction G.parent ℝ ⊤) (J : ℕ) (s : ℝ) (w : TestFunction Ω ℝ ⊤) :=
  ∀ x : V, w (t + s • x) = all φ J x

theorem placed_energy (hs : 0 < s) (hc : G.count = 2)
    (φ : TestFunction G.parent ℝ ⊤) (J : ℕ) (w : TestFunction Ω ℝ ⊤) (hw : Placed t φ J s w) :
    ‖H01_gradient Ω (H01_test Ω w)‖ =
      ‖H01_gradient G.parent (H01_test G.parent φ)‖*(Real.sqrt 2)^J := by
  let e := LinearIsometryEquiv.refl ℝ V
  have he : (w : V → ℝ) = similarityTransport e t s (all φ J) := by
    funext x
    have h := hw (s⁻¹ • (x-t))
    rw [smul_inv_smul₀ hs.ne',add_sub_cancel] at h
    exact h
  rw [← energy hc φ J]
  have he' : ‖H01_gradient Ω (H01_test Ω w)‖^2 =
      ‖H01_gradient G.outer (H01_test G.outer (all φ J))‖^2 := by
    rw [test_gradient_energy_integral,test_gradient_energy_integral,he,
      similarityTransport_integral_energy (by decide) _ _ hs
        ((all φ J).contDiff.of_le (by simp)) ((all φ J).contDiff.of_le (by simp))]
    simp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he'

end RitzPk.PlanarV5.Copies
end
