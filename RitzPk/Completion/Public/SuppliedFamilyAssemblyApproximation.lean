import RitzPk.Completion.Public.SuppliedFamilyAssemblyGeometry

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Filter
open Geometry.FixedGrid
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

section Family
variable (hd : 2≤d) (B : MappedCatalogue Ω) (k : ℕ)
  (tests : DenseTests Ω) (threshold : ℕ→ℕ)
  (A : AllLaterRefinementTests B k tests threshold)
  (hA : ∀ i r, A.mesh i r=dyadicMesh (B.realization i) r)
  (index level : ℕ→ℕ)
  (host : ∀ J, Fin (dyadicMesh (B.realization (index J)) (level J)).n)
  (N : ∀ J, BoundaryFittedMesh (Geometry.FixedHost.referenceOpen
    (dyadicMesh (B.realization (index J)) (level J)) (host J)))
  (hboundary : ∀ J, simplexBoundaryComplex (Geometry.FixedChart.referenceBasis
    (dyadicMesh (B.realization (index J)) (level J)) (host J))≤(N J).complex)

/-- The same actual mesh occurs in the finite-test and limiting claims. -/
def completedMesh (J : ℕ) : MappedMesh Ω :=
  (dyadicReplacement hd (B.realization (index J)) (level J) (host J) (N J)
    (hboundary J)).mesh

include A hA

theorem completed_finite_tests (hlevel : ∀ J, threshold (index J)≤level J)
    (J j : ℕ) (hj : j≤ index J) :
    ∃ v : ((completedMesh hd B index level host N hboundary J).pkStage k).V,
      ‖H01_test Ω (tests.test j)-(show H01 Ω from v.val)‖≤1/(index J+1 : ℝ) := by
  have ha := A.allLater (index J) (level J) (hlevel J) j hj
  rw [hA (index J) (level J)] at ha
  obtain ⟨v,hv⟩ := ha
  exact ⟨⟨v.val,(dyadicReplacement hd (B.realization (index J)) (level J)
    (host J) (N J) (hboundary J)).fullSpace_le k v.property⟩,hv⟩

theorem completed_allLater_approximation
    (cofinal : Tendsto index atTop atTop)
    (hlevel : ∀ J, threshold (index J)≤level J) :
    ∀ u : H01 Ω, ∀ ε : ℝ, 0<ε → ∀ᶠ J in atTop,
      ∃ v : ((completedMesh hd B index level host N hboundary J).pkStage k).V,
        ‖u-(show H01 Ω from v.val)‖<ε := by
  refine allLater_of_cofinal_dyadic_obligations B.realization k tests.test tests.dense
    threshold ?_ index level cofinal hlevel
    (completedMesh hd B index level host N hboundary)
    (fun J => (dyadicReplacement hd (B.realization (index J)) (level J)
      (host J) (N J) (hboundary J)).subdivision k)
  intro i r hr j hj
  have ha := A.allLater i r hr j hj
  rw [hA i r] at ha
  exact ha

theorem completed_ritz_gradient_converges
    (cofinal : Tendsto index atTop atTop)
    (hlevel : ∀ J, threshold (index J)≤level J) (u : H01 Ω) :
    Tendsto (fun J => ‖H01_gradient Ω
      (u-(show H01 Ω from ((completedMesh hd B index level host N hboundary J).pkStage k).ritz hd u))‖)
      atTop (𝓝 0) := by
  have ha := completed_allLater_approximation hd B k tests threshold A hA
    index level host N hboundary cofinal hlevel
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨J₀,hJ₀⟩ := eventually_atTop.mp (ha u ε hε)
  refine ⟨J₀,?_⟩
  intro J hJ
  obtain ⟨v,hv⟩ := hJ₀ J hJ
  let M := completedMesh hd B index level host N hboundary J
  have hritz := @finiteTrialRitz_best_approximation d Ω (M.pkStage k).V
    (M.pkStage k).finite hd M.bounded u v
  have hbound : ‖H01_gradient Ω (u-(show H01 Ω from (M.pkStage k).ritz hd u))‖ < ε :=
    hritz.trans_lt
      ((Geometry.gradient_le_graph_norm Ω (u-(show H01 Ω from v.val))).trans_lt hv)
  simpa only [Real.dist_eq,sub_zero,
    abs_of_nonneg (norm_nonneg _)] using hbound

theorem completed_ritz_H01_converges
    (cofinal : Tendsto index atTop atTop)
    (hlevel : ∀ J, threshold (index J)≤level J) (u : H01 Ω) :
    Tendsto (fun J => ‖u-
      (show H01 Ω from ((completedMesh hd B index level host N hboundary J).pkStage k).ritz hd u)‖)
      atTop (𝓝 0) := by
  exact meshRitzConverges_of_approximation
    (completedMesh hd B index level host N hboundary) (fun _ _ => k) hd
    (completed_allLater_approximation hd B k tests threshold A hA
      index level host N hboundary cofinal hlevel) u

end Family
end RitzPk.Completion.Public.SuppliedFamily
