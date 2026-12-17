import RitzPk.StepsV9Main
import RitzPk.FixedDomains
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Plain
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} [NeZero d]
open Completion.Geometry
open GaugeLevel PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {X : Base Ω} {K : ℝ≥0}
variable {U : FixedRealization (innerDomain X.B)} {Y : Stage U 1}

omit [NeZero d] in
theorem affine {F : E d → E d} (hf : VectorPolynomial 1 F)
    (x : E d) (A₀ : E d ≃L[ℝ] E d) (h : fderiv ℝ F x = A₀.toContinuousLinearMap) :
    ∃ e : E d ≃ᵃ[ℝ] E d, F = e := by
  choose c B hB using fun j => (mem_affineFunctions_iff _).mp
    ((totalDegree_one_eq_affine d).le (hf j))
  let A : E d →ₗ[ℝ] E d :=
    { toFun := fun v => WithLp.toLp 2 (fun j => B j v)
      map_add' := by intro u v; ext j; exact map_add (B j) u v
      map_smul' := by intro t v; ext j; exact map_smul (B j) t v }
  have he : F = fun v => WithLp.toLp 2 c + A.toContinuousLinearMap v := by
    funext v
    ext j
    exact (congrFun (hB j) v).symm
  have hD : fderiv ℝ F = fun _ => A.toContinuousLinearMap := by
    funext v
    rw [he]
    exact (A.toContinuousLinearMap.hasFDerivAt.const_add (WithLp.toLp 2 c)).fderiv
  rw [hD] at h
  change A.toContinuousLinearMap = A₀.toContinuousLinearMap at h
  refine ⟨A₀.toLinearEquiv.toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ _ (WithLp.toLp 2 c)),?_⟩
  rw [he,h]
  rfl

theorem is_affine (Y : Stage U 1) (i : Fin Y.mesh.n) :
    ∃ e : E d ≃ᵃ[ℝ] E d, (Y.mesh.T i).forward = e := by
  obtain ⟨x,hx⟩ := affineBasisHull_interior_nonempty (FixedChart.referenceBasis Y.mesh i)
  have hy := interior_subset hx
  rw [FixedChart.referenceBasis_hull] at hy
  obtain ⟨A,hA⟩ := Y.nonsingular i x hy
  exact affine (Y.degree i) x A hA

end RitzPk.FitV9.Tube.Plain
end
