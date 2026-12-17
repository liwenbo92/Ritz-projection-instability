import RitzPk.Completion.Geometry.FixedChartTopology
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic

/-!
# Recover the full derivative on the boundary of a reference simplex

A metric inverse bound on the closed simplex and a C¹ extension suffice.
First use one-sided vector slopes through interior points. Then use
continuity of the derivative, taking limits only from the interior.
No bound on the extension outside the simplex enters.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.CellwiseLift
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology

variable {d : ℕ} {S U : Set (E d)} {g : E d → E d} {L : ℝ}

theorem lower_at_interior
    (hl : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ L * dist (g x) (g y))
    {x : E d} (hx : x ∈ interior S) (hg : DifferentiableAt ℝ g x) (v : E d) :
    ‖v‖ ≤ L * ‖fderiv ℝ g x v‖ := by
  have hray : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul,id_eq] using! ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun t : ℝ => g (x + t • v)) (fderiv ℝ g x v) 0 := by
    simpa only [Function.comp_def] using!
      hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 hray (by simp)
  have hs : Tendsto (fun t : ℝ => t⁻¹ • (g (x + t • v) - g x)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ g x v)) := by
    simpa only [zero_add,zero_smul,add_zero] using hcomp.tendsto_slope_zero_right
  have hr : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa only [zero_smul,add_zero] using
      hray.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hstay : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • v ∈ S :=
    hr.eventually (mem_interior_iff_mem_nhds.mp hx)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.mul hs.norm)
  filter_upwards [hpos,hstay] with t ht hxt
  have h := hl _ hxt x (interior_subset hx)
  rw [show dist (x+t • v) x = t * ‖v‖ by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht]] at h
  change ‖v‖ ≤ L * ‖t⁻¹ • (g (x + t • v) - g x)‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht),← dist_eq_norm]
  calc
    ‖v‖ = t⁻¹ * (t * ‖v‖) := by rw [← mul_assoc,inv_mul_cancel₀ ht.ne',one_mul]
    _ ≤ t⁻¹ * (L * dist (g (x + t • v)) (g x)) :=
      mul_le_mul_of_nonneg_left h (inv_pos.mpr ht).le
    _ = _ := mul_left_comm _ _ _

/-- The quantifier over directions is unrestricted at every boundary
point, even a vertex. A limit of mere injectivity would not suffice. -/
theorem lower_on_closed_cell (hd : S ⊆ closure (interior S))
    (ho : IsOpen U) (hu : S ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (hl : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ L * dist (g x) (g y))
    {x : E d} (hx : x ∈ S) (v : E d) :
    ‖v‖ ≤ L * ‖fderiv ℝ g x v‖ := by
  have hc : ContinuousOn (fun y => L * ‖fderiv ℝ g y v‖) U :=
    continuousOn_const.mul ((hg.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply
      continuousOn_const).norm
  have ht : ContinuousWithinAt (fun y => L * ‖fderiv ℝ g y v‖) (interior S) x :=
    (hc x (hu hx)).mono (interior_subset.trans hu)
  haveI : (𝓝[interior S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd hx)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact lower_at_interior hl hy
    ((hg.contDiffAt (ho.mem_nhds (hu (interior_subset hy)))).differentiableAt one_ne_zero) v

/-- The full linear isomorphism used by the fixed-chart interfaces. -/
theorem nonsingular_on_closed_cell (hd : S ⊆ closure (interior S))
    (ho : IsOpen U) (hu : S ⊆ U) (hg : ContDiffOn ℝ 1 g U)
    (hl : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ L * dist (g x) (g y))
    {x : E d} (hx : x ∈ S) :
    ∃ A : E d ≃L[ℝ] E d, fderiv ℝ g x = A.toContinuousLinearMap := by
  let D := fderiv ℝ g x
  have hinj : Function.Injective D.toLinearMap := by
    intro u v huv
    change D u = D v at huv
    have h : ‖u-v‖ ≤ L * ‖D (u-v)‖ := lower_on_closed_cell hd ho hu hg hl hx (u-v)
    rw [map_sub,huv,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  let A : E d ≃L[ℝ] E d := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj,LinearMap.surjective_of_injective hinj⟩).toContinuousLinearEquiv
  exact ⟨A,rfl⟩

/-- Construct the volume extension of arbitrary finite order for a
fixed realization. Its own chart bound supplies the lower estimate. -/
def regularCell {m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
    (R : FixedRealization Ω) (i : Fin R.mesh.n) (hm : 1 ≤ m)
    (U : Set (E d)) (ho : IsOpen U) (hu : (R.mesh.T i).refCell ⊆ U)
    (hg : ContDiffOn ℝ m (R.mesh.T i).forward U) :
    RegularCellExtension (R.mesh.T i) m where
  neighborhood := U
  neighborhood_open := ho
  contains := hu
  regular := hg
  nonsingular := by
    intro x hx
    have hd : (R.mesh.T i).refCell ⊆ closure (interior (R.mesh.T i).refCell) := by
      rw [← FixedChart.referenceBasis_hull]
      exact affineBasisHull_subset_closure_interior (FixedChart.referenceBasis R.mesh i)
    refine nonsingular_on_closed_cell (L := R.chartBound i) hd ho hu
      (hg.of_le (by exact_mod_cast hm)) ?_ hx
    intro a ha b hb
    obtain ⟨hpos,hbi⟩ := R.chartBiLipschitz i
    rw [mul_comm]
    exact (div_le_iff₀ hpos).mp (hbi a ha b hb).1

end RitzPk.Completion.Geometry.CellwiseLift
