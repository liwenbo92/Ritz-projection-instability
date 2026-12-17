import RitzPk.Completion.Geometry.PersistentFixedDifferentiation
import RitzPk.Completion.Core.NodalApproximationCriterion

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Set Metric MeasureTheory Filter CompatibleNodal
open scoped Classical Topology Distributions

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- Full degree-k approximation on every sufficiently late member of
the actual raw family. Original maps and shape/fineness prove the result;
there is no assumption of approximation on the produced family. -/
theorem allLater_H01Approximation (hd : 0 < d) (R : FixedRealization D)
    (S : ℕ → RawSubdivision R) {κ : ℝ} (hκ : 0 < κ)
    (hshape : ∀ j a, 0 < physicalInradius ((S j).mesh.T a).refCell ∧
      diam ((S j).mesh.T a).refCell /
        physicalInradius ((S j).mesh.T a).refCell ≤ κ)
    (hfine : Tendsto (fun j => (S j).mesh.maxDiameter) atTop (𝓝 0))
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ u : H01 D, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ v : (((S j).mesh).pkStage k).V, ‖u-(show H01 D from v.val)‖ < ε := by
  apply NodalApproximation.allLater_H01Approximation hd
    (fun j => (S j).realization) hfine ?_ ?_ k hk
  · intro φ
    have hcells : ∀ᵐ x ∂volume, ∀ i : Fin R.mesh.n,
        x ∈ (R.mesh.T i).cell →
        Tendsto (fun j => fderiv ℝ (interpolant (S j).mesh φ) x)
          atTop (𝓝 (fderiv ℝ (φ : E d → ℝ) x)) := by
      apply ae_all_iff.mpr
      intro i
      exact (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
        (ae_derivative_tendsto_on_original_cell R S hκ hshape hfine φ
          (φ.contDiff.differentiable (by simp)) i)
    filter_upwards [hcells] with x hx hxD
    have hxC := subset_closure hxD
    rw [R.mesh.cover] at hxC
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxC
    exact hx i hi
  · intro φ
    obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
      φ.hasCompactSupport φ.contDiff (by simp)
    obtain ⟨C, hC, hbound⟩ := ae_interpolant_derivative_bound R S hκ hshape φ hL
    refine ⟨C, hC, ?_⟩
    filter_upwards [hbound] with x hx
    intro j hxD
    have hxC := subset_closure hxD
    rw [(S j).mesh.cover] at hxC
    obtain ⟨a, ha⟩ := mem_iUnion.mp hxC
    exact hx j a ha

/-- A geometric full-space inclusion preserves the very same H01
approximants. In particular an affine reference normalization on the
identical physical cells does not require another density argument. -/
theorem allLater_H01Approximation_of_subdivision (hd : 0 < d)
    (R : FixedRealization D) (S : ℕ → RawSubdivision R)
    {κ : ℝ} (hκ : 0 < κ)
    (hshape : ∀ j a, 0 < physicalInradius ((S j).mesh.T a).refCell ∧
      diam ((S j).mesh.T a).refCell /
        physicalInradius ((S j).mesh.T a).refCell ≤ κ)
    (hfine : Tendsto (fun j => (S j).mesh.maxDiameter) atTop (𝓝 0))
    (M : ℕ → MappedMesh D) (k : ℕ) (hk : 1 ≤ k)
    (refinement : ∀ j, MappedSubdivision (fun _ => k) (S j).mesh.T
      (fun _ => k) (M j).T) :
    ∀ u : H01 D, ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
      ∃ v : ((M j).pkStage k).V, ‖u-(show H01 D from v.val)‖ < ε := by
  intro u ε hε
  filter_upwards [allLater_H01Approximation hd R S hκ hshape hfine k hk u ε hε]
    with j hj
  obtain ⟨v, hv⟩ := hj
  exact ⟨⟨(show H01 D from v.val), (refinement j).fullSpace_le D v.property⟩, hv⟩

end RitzPk.Completion.Geometry.PersistentFixed
