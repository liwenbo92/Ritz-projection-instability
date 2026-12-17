import RitzPk.MomentV5Pair
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open scoped Classical ENNReal Topology
local notation "V" => E 2
local notation "P" => V →ᵃ[ℝ] ℝ
variable {Ω : TopologicalSpace.Opens V}
open LocalEnergy Completion

open scoped Distributions ContDiff
open InnerProductSpace
variable (hΩ : Bornology.IsBounded (Ω : Set V))

include hΩ in
theorem multiply {f : V → ℝ} {g : V → V} (hf : ContDiff ℝ ∞ f) (hg : Continuous g)
    (hd : ∀ x y, fderiv ℝ f x y = inner ℝ (g x) y)
    (u : H01 Ω) :
    ∃ v : H01 Ω, H01_value Ω v =ᵐ[volume] (fun x => f x * H01_value Ω u x) ∧
      H01_gradient Ω v =ᵐ[volume]
        (fun x => f x • H01_gradient Ω u x + H01_value Ω u x • g x) := by
  let A := pair hΩ f g hf.continuous hg
  have hc : IsClosed (A ⁻¹' (H01 Ω : Set (GraphL2 2))) :=
    (H01_isClosed Ω).preimage (pair_cont hΩ hf.continuous hg)
  have hi : Set.range (testPairLinear Ω) ⊆ A ⁻¹' (H01 Ω : Set (GraphL2 2)) := by
    rintro _ ⟨φ,rfl⟩
    let ψ : TestFunction Ω ℝ ⊤ := ⟨fun x => f x * φ x, hf.mul φ.contDiff,
      φ.hasCompactSupport.mul_left, (tsupport_mul_subset_right (f:=f) (g:=(φ : V → ℝ))).trans
        φ.tsupport_subset⟩
    have hψ (x : V) : gradient ψ x = f x • gradient φ x + φ x • g x := by
      apply ext_inner_right ℝ
      intro y
      have h := ((hf.differentiable (by simp) x).hasFDerivAt).mul
        (φ.contDiff.differentiable (by simp) x).hasFDerivAt
      change HasFDerivAt (ψ : V → ℝ) _ x at h
      rw [inner_gradient_left,h.fderiv,inner_add_left,real_inner_smul_left,
        real_inner_smul_left,inner_gradient_left]
      simp [hd,mul_comm]
    have he : A (testPairLinear Ω φ) = testPairLinear Ω ψ := by
      obtain ⟨hv,hw⟩ := pair_ae hΩ hf.continuous hg _ (testPairLinear_mem_H01 Ω φ)
      apply Prod.ext
      · apply Lp.ext
        apply hv.trans
        filter_upwards [testPairLinear_value_ae Ω φ,testPairLinear_value_ae Ω ψ] with x ha hb
        rw [ha,hb]
        rfl
      apply Lp.ext
      apply hw.trans
      filter_upwards [testPairLinear_value_ae Ω φ,testPairLinear_gradient_ae Ω φ,
        testPairLinear_gradient_ae Ω ψ] with x ha hb hc'
      rw [ha,hb,hc',hψ]
    change A (testPairLinear Ω φ) ∈ H01 Ω
    exact he.symm ▸ testPairLinear_mem_H01 Ω ψ
  exact ⟨⟨A u.val,(hc.closure_subset_iff.mpr hi) u.property⟩,
    pair_ae hΩ hf.continuous hg _ u.property⟩

end RitzPk.PlanarV5
