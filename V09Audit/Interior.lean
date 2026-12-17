import V09Audit.Hessian
import RitzPk.CompactInterpolationInterior
noncomputable section
set_option autoImplicit false
namespace RitzPk.CompactInterpolation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Set Metric Filter Completion Completion.Public MeasureTheory
open scoped Classical Topology Distributions NNReal
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ : ℝ}

theorem interior_estimate (Ω : TopologicalSpace.Opens (E d)) (hκ : 0 < κ)
    (B : AffineInteriorFamily Ω κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : TestFunction Ω ℝ ⊤,
      ∃ K : Set (E d), IsCompact K ∧ K ⊆ (Ω : Set (E d)) ∧
      ∀ᶠ j in atTop, tsupport (interpolant (B.mesh j) 1 u) ⊆ K ∧
        ∃ v : H01 Ω, v ∈ ((B.mesh j).pkStage 1).V ∧
        (H01_value Ω v : E d → ℝ) =ᵐ[volume] interpolant (B.mesh j) 1 u ∧
        ‖H01_gradient Ω (H01_test Ω u - v)‖ ≤ C * (B.mesh j).maxDiameter *
          Real.sqrt (volume.real (Ω : Set (E d))) * (⨆ x, ‖iteratedFDeriv ℝ 2 u x‖) := by
  obtain ⟨C,hC,h⟩ := affine_hessian Ω (B.mesh 0).bounded hκ
  refine ⟨C,hC,?_⟩
  intro u
  let L := ⨆ x, ‖iteratedFDeriv ℝ 2 u x‖
  have hh (x) : ‖iteratedFDeriv ℝ 2 u x‖ ≤ L := by
    have hc : Continuous (fun y => ‖iteratedFDeriv ℝ 2 u y‖) :=
      (u.contDiff.continuous_iteratedFDeriv (m:=2)
        (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).norm
    obtain ⟨D,hD⟩ := (u.hasCompactSupport.image_of_continuousOn hc.continuousOn).bddAbove
    refine le_ciSup (f:=fun y => ‖iteratedFDeriv ℝ 2 u y‖) ?_ x
    refine ⟨max D 0,?_⟩
    rintro _ ⟨y,rfl⟩
    by_cases hy : y ∈ tsupport u
    · exact (hD ⟨y,hy,rfl⟩).trans (le_max_left _ _)
    have he : iteratedFDeriv ℝ 2 u y = 0 := by
      by_contra hn
      exact hy (support_iteratedFDeriv_subset 2 hn)
    dsimp only
    rw [he,norm_zero]
    exact le_max_right _ _
  obtain ⟨K,hK,hs,hu,hl⟩ := neighborhood_of_affineInterior (κ := κ) u B.mesh B.eventuallyAffine
    (Eventually.of_forall B.faceToFace) (Eventually.of_forall (fun j i _ => B.shape j i))
  refine ⟨K,hK,hs,?_⟩
  filter_upwards [h u ⟨L,(norm_nonneg _).trans (hh 0)⟩ hh B.mesh B.fine K hK hs hu hl,
    eventually_protected u u.hasCompactSupport K hu B.mesh B.fine] with j hv hp
  refine ⟨closure_minimal ?_ hK.isClosed,hv⟩
  intro x hx
  by_contra hxK
  have h0 := error_zero_outside (le_refl 1) hp (hu.trans interior_subset) hxK
  have hz : u x = 0 := by
    by_contra hne
    exact hxK (interior_subset (hu (subset_tsupport _ hne)))
  exact hx ((sub_eq_zero.mp h0).symm.trans hz)
end RitzPk.CompactInterpolation
end
