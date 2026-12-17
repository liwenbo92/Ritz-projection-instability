import RitzPk.Seeds.DeterminantSpectrum
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Matrix
noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped ENNReal NNReal
variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [Module ℝ X]

theorem matrix_radius_v09 (A : Matrix ι ι ℂ) :
    1 < spectralRadius ℂ A ↔ ∃ z : ℂ, ∃ v : ι → ℂ, v ≠ 0 ∧ A.mulVec v = z • v ∧ 1 < ‖z‖ := by
  have norm (z : ℂ) : 1 < (‖z‖₊ : ℝ≥0∞) ↔ 1 < ‖z‖ := by
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
    exact_mod_cast (show (1:ℝ) < (‖z‖₊ : ℝ) ↔ 1 < ‖z‖ from Iff.rfl)
  unfold spectralRadius
  simp only [lt_iSup_iff, norm]
  constructor
  · rintro ⟨z,hz,hn⟩
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
    obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
    exact ⟨z,v,hv.2,hv.apply_eq_smul,hn⟩
  · rintro ⟨z,v,hv,he,hn⟩
    have h : Module.End.HasEigenvector A.toLin' z v := ⟨Module.End.mem_eigenspace_iff.mpr he,hv⟩
    refine ⟨z,?_,hn⟩
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector h

/-- Any real basis of the entire trace space may be used. -/
theorem expanding_iff_radius_v09 (b : Module.Basis ι ℝ X) (M : Module.End ℝ X) :
    Nonempty (ExpandingPair M) ↔
      1 < spectralRadius ℂ ((LinearMap.toMatrix b b M).map Complex.ofReal) := by
  rw [matrix_radius_v09]
  constructor
  · rintro ⟨p⟩
    let z : ℂ := ⟨p.a,p.b⟩
    let v : ι → ℂ := fun i => ⟨b.equivFun p.x i,b.equivFun p.y i⟩
    have hc (u : X) : (LinearMap.toMatrix b b M).mulVec (b.equivFun u) =
        b.equivFun (M u) := LinearMap.toMatrix_mulVec_repr b b M u
    refine ⟨z,v,?_,?_,Complex.one_lt_normSq_iff.mp ?_⟩
    · intro hz
      have hx : p.x = 0 := by
        apply b.equivFun.injective
        rw [map_zero]
        exact funext fun i => congrArg Complex.re (congrFun hz i)
      have hy : p.y = 0 := by
        apply b.equivFun.injective
        rw [map_zero]
        exact funext fun i => congrArg Complex.im (congrFun hz i)
      exact p.nonzero.elim (fun h => h hx) (fun h => h hy)
    · funext i
      apply Complex.ext
      · have hh := congrFun (hc p.x) i
        rw [p.first,map_sub,map_smul,map_smul] at hh
        simpa [v,z,Matrix.mulVec,dotProduct,Complex.mul_re] using hh
      · have hh := congrFun (hc p.y) i
        rw [p.second,map_add,map_smul,map_smul] at hh
        simpa [v,z,Matrix.mulVec,dotProduct,Complex.mul_im,add_comm] using hh
    · simpa only [Complex.normSq_apply,z,pow_two] using p.expands
  · rintro ⟨z,v,hv,hm,hn⟩
    exact expandingPair_of_matrix_eigenvector b M z v hv hm hn
end RitzPk
