import RitzPk.Completion.Public.NormalizedData
import RitzPk.Completion.Geometry.WeakHessian

/-! Actual weak second derivatives from the closed-cell C¹ Lipschitz estimates. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology ENNReal Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure WeakSecondFamily (mesh : ℕ → MappedMesh Ω) (G : RegularGeometryConstants) where
  forward : ∀ J i, WeakHessianOn ((mesh J).T i).forward
    ⟨interior ((mesh J).T i).refCell,isOpen_interior⟩
  inverse : ∀ J i, WeakHessianOn ((mesh J).T i).inverse
    ⟨interior ((mesh J).T i).cell,isOpen_interior⟩
  forwardBound : ∀ J i, ∀ᵐ x ∂volume.restrict (interior ((mesh J).T i).refCell),
    ‖(forward J i).field x‖ ≤ G.forward 2*(Metric.diam ((mesh J).T i).cell)^2
  inverseBound : ∀ J i, ∀ᵐ x ∂volume.restrict (interior ((mesh J).T i).cell),
    ‖(inverse J i).field x‖ ≤ G.inverse 2*(Metric.diam ((mesh J).T i).cell)^(-(2 : ℝ))

/-- The C^(1,1) endpoint follows on the same meshes with the same two
structural constants, without assuming a continuous second derivative. -/
theorem NormalizedHolderMaps.weakSecondFamily {mesh : ℕ → MappedMesh Ω}
    {G : RegularGeometryConstants} (H : NormalizedHolderMaps mesh 1 1 G) :
    Nonempty (WeakSecondFamily mesh G) := by
  have hf (J : ℕ) (i : Fin (mesh J).n) :
      ∃ W : WeakHessianOn ((mesh J).T i).forward
          ⟨interior ((mesh J).T i).refCell,isOpen_interior⟩,
        ∀ᵐ x ∂volume.restrict (interior ((mesh J).T i).refCell),
          ‖W.field x‖ ≤ G.forward 2*(Metric.diam ((mesh J).T i).cell)^2 := by
    apply Geometry.weakHessianOn_interior _ _ _ (mul_nonneg (G.forward_pos 2).le (sq_nonneg _))
    intro x hx y hy
    have he : ((1 : ℕ) : ℝ)+1 = ((2 : ℕ) : ℝ) := by norm_num
    simpa only [he,Real.rpow_natCast,Real.rpow_one] using
      H.forwardHolder J i x hx y hy
  have hi (J : ℕ) (i : Fin (mesh J).n) :
      ∃ W : WeakHessianOn ((mesh J).T i).inverse
          ⟨interior ((mesh J).T i).cell,isOpen_interior⟩,
        ∀ᵐ x ∂volume.restrict (interior ((mesh J).T i).cell),
          ‖W.field x‖ ≤ G.inverse 2*(Metric.diam ((mesh J).T i).cell)^(-(2 : ℝ)) := by
    apply Geometry.weakHessianOn_interior _ _ _ (mul_nonneg (G.inverse_pos 2).le
      (Real.rpow_nonneg Metric.diam_nonneg _))
    intro x hx y hy
    have he : ((1 : ℕ) : ℝ)+1 = 2 := by norm_num
    simpa only [he,Real.rpow_one] using
      H.inverseHolder J i x hx y hy
  choose forward hforward using hf
  choose inverse hinverse using hi
  exact ⟨⟨forward,inverse,hforward,hinverse⟩⟩

end RitzPk.Completion.Public
