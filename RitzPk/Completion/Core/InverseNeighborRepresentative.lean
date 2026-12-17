import RitzPk.Completion.Core.CoordinateNecessityH01
import RitzPk.Completion.Core.InverseNeighborPhysicalGradient
import RitzPk.Completion.Geometry.HostLowProbeRegularity
import RitzMain.Realization.WeakPairMollification

/-!
# The actual full-Pk representative and its uniform local upgrade

The first, mesh-dependent constant is used only to select one globally
continuous representative of the actual H01 class.  It never enters a
uniform estimate.  Equality with each original full polynomial holds
on the entire closed cell, including every higher-order node.

The second theorem upgrades this same representative on a genuine
convex physical open set from its actual H01 essential gradient bound.
Thus no derivative-to-Lipschitz implication on a nonconvex cell occurs.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open CoordinateNecessity Geometry.Host
open scoped Classical BigOperators NNReal ENNReal Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem exists_fullPk_continuous_representative
    (R : FixedRealization Ω) (k : ℕ) (u : (R.mesh.pkStage k).V) :
    ∃ (C : ℝ≥0) (g : E d → ℝ) (p : Fin R.mesh.n → totalDegreeSpace d k),
      LipschitzWith C g ∧
      (H01_value Ω (show H01 Ω from u.val) : E d → ℝ) =ᵐ[volume] g ∧
      (H01_gradient Ω (show H01 Ω from u.val) : E d → E d)
        =ᵐ[volume.restrict (Ω : Set (E d))] gradient g ∧
      (∀ i, EqOn g (physicalPull (R.mesh.T i) (p i).val) (R.mesh.T i).cell) ∧
      (∀ i, H01_gradient Ω (show H01 Ω from u.val)
        =ᵐ[volume.restrict (R.mesh.T i).cell]
          gradient (physicalPull (R.mesh.T i) (p i).val)) := by
  let v := trialFreeProbe R.mesh k u
  obtain ⟨C,hC⟩ := freeProbe_exists_finite_gradient_bound R (fun _ => k) v
  have hr := restrictL2_coeFn (Ω : Set (E d)) (H01_gradient Ω (show H01 Ω from u.val))
  have hΩ : ∀ᵐ x ∂volume.restrict (Ω : Set (E d)),
      ‖H01_gradient Ω (show H01 Ω from u.val) x‖≤(C : ℝ) := by
    filter_upwards [hC,hr] with x hx he
    change v.gradient x=H01_gradient Ω (show H01 Ω from u.val) x at he
    rwa [he] at hx
  have hglobal : ∀ᵐ x ∂(volume : Measure (E d)),
      ‖H01_gradient Ω (show H01 Ω from u.val) x‖≤(C : ℝ) := by
    filter_upwards [(ae_restrict_iff' Ω.isOpen.measurableSet).mp hΩ,
      (H01_zero_outside Ω (show H01 Ω from u.val).property).2] with x hx hz
    by_cases hxΩ : x∈(Ω : Set (E d))
    · exact hx hxΩ
    · have hzero : H01_gradient Ω u.val x = 0 := hz hxΩ
      rw [hzero,norm_zero]
      exact C.coe_nonneg
  have hgraph : ∀ᵐ x ∂volume.restrict (univ : Set (E d)),
      ‖((show H01 Ω from u.val) : GraphL2 d).2 x‖≤(C : ℝ) := by
    simpa only [Measure.restrict_univ] using! hglobal
  obtain ⟨g,hg,hvg⟩ := WeakPairMollification.exists_lipschitzRepresentative_on_convexOpen
    ((show H01 Ω from u.val) : GraphL2 d) (H01_hasWeakGradientL2 Ω (show H01 Ω from u.val).property)
    univ isOpen_univ convex_univ hgraph
  have hv : (H01_value Ω (show H01 Ω from u.val) : E d → ℝ) =ᵐ[volume] g := by
    simpa only [Measure.restrict_univ,H01_value_apply] using! hvg
  have hvfree : v.value =ᵐ[volume.restrict (Ω : Set (E d))] g :=
    (restrictL2_coeFn (Ω : Set (E d)) (H01_value Ω (show H01 Ω from u.val))).trans
      (ae_restrict_of_ae hv)
  have hgradfree := freeProbe_gradient_eq_lipschitz_on v Ω.isOpen (Subset.refl _) hg hvfree
  have hgrad : (H01_gradient Ω (show H01 Ω from u.val) : E d → E d)
      =ᵐ[volume.restrict (Ω : Set (E d))] gradient g := hr.symm.trans hgradfree
  choose p hpval hpgrad using exists_trial_polynomial_value_gradient R k u
  refine ⟨C,g,p,hg,hv,hgrad,?_,hpgrad⟩
  intro i
  let T := R.mesh.T i
  have hgc : g =ᵐ[volume.restrict T.cell] physicalPull T (p i).val :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae hv.symm) (hpval i)
  have hforward := closedCell_ae_forward T (R.chartBiLipschitz i) hgc
  have href : (g ∘ T.forward) =ᵐ[volume.restrict T.refCell] (p i).val := by
    filter_upwards [hforward,ae_restrict_mem (chart_ref_compact T).measurableSet]
      with ξ hξ hξref
    simpa only [Function.comp_apply,physicalPull,T.leftInverse hξref] using hξ
  have hwhole : EqOn (g ∘ T.forward) (p i).val T.refCell := by
    apply Measure.eqOn_of_ae_eq href
      (hg.continuous.continuousOn.comp T.forwardCont (mapsTo_univ _ _))
      (totalDegree_contDiff (p i).property).continuous.continuousOn
    have hb := affineBasisHull_subset_closure_interior (CompatibleNodal.referenceBasis R.mesh i)
    simpa only [affineBasisHull,CompatibleNodal.referenceBasis_hull] using hb
  intro x hx
  have he := hwhole (T.mapsInverse hx)
  simpa only [Function.comp_apply,T.rightInverse hx,physicalPull] using he

/-- Only this local, uniform constant is allowed into subsequent
oscillation estimates.  The original global representative is kept. -/
theorem representative_lipschitzOn_of_ae_gradient
    (u : H01 Ω) {g : E d → ℝ} (hg : Continuous g)
    (hvalue : (H01_value Ω u : E d → ℝ) =ᵐ[volume] g)
    {U : Set (E d)} (hU : IsOpen U) (hconv : Convex ℝ U)
    {C : ℝ≥0}
    (hgradient : ∀ᵐ x ∂volume.restrict U, ‖H01_gradient Ω u x‖≤(C : ℝ)) :
    LipschitzOnWith C g U := by
  obtain ⟨f,hf,hvf⟩ := WeakPairMollification.exists_lipschitzRepresentative_on_convexOpen
    (u : GraphL2 d) (H01_hasWeakGradientL2 Ω u.property) U hU hconv hgradient
  have hgf : g =ᵐ[volume.restrict U] f :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae hvalue.symm) hvf
  have he : EqOn g f U := Measure.eqOn_open_of_ae_eq hgf hU hg.continuousOn hf.continuous.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [he hx,he hy]
  exact hf.dist_le_mul x y

theorem representative_lipschitzOn_closedBall
    (u : H01 Ω) {g : E d → ℝ} (hg : Continuous g)
    (hvalue : (H01_value Ω u : E d → ℝ) =ᵐ[volume] g)
    (z : E d) {r s : ℝ} (hrs : r<s) {C : ℝ≥0}
    (hgradient : ∀ᵐ x ∂volume.restrict (ball z s),
      ‖H01_gradient Ω u x‖≤(C : ℝ)) :
    LipschitzOnWith C g (closedBall z r) :=
  (representative_lipschitzOn_of_ae_gradient u hg hvalue isOpen_ball
    (convex_ball z s) hgradient).mono (closedBall_subset_ball hrs)

end RitzPk.Completion.InverseNeighbor
