import RitzPk.Completion.Public.PolynomialLimitComparison
import RitzPk.Completion.Public.PolynomialImages
import RitzPk.Completion.Public.PolynomialFamily
import RitzPk.Completion.Geometry.Approximation

/-! The forward map is the same map at both reference resolutions.
The two transports have different source meshes. Their action on H01
is identical by construction. No metric convergence implies density. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter Metric MeasureTheory
open scoped Topology Classical ENNReal Distributions NNReal

variable {d k q start gap : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
  {err : ℝ → ℝ} {H : PersistentHistoryConstants d k} {C : StructuralConstants d B}
  {W : Levels q err start gap} {β : ℝ}

structure Comparison (T : History Ω C H W β) (R : FixedRealization Ω)
    (seams : Set (E d)) (G : PolynomialGeometryConstants) where
  ambientContains : Ω ≤ B
  unchanged : ∀ J, FixedRefinement R (T.reference J)
  dense : ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε →
    ∃ i, ∃ v : ((T.reference i).pkStage k).V, ‖u - (show H01 Ω from v.val)‖ < ε
  lift : ∀ J, FullSpaceEquivalence (T.reference J) (T.mesh J) k
  physicalCellImage : ∀ J i, (lift J).forward.forward '' ((T.reference J).T i).cell =
    ((T.mesh J).T (T.physicalCell J i)).cell
  compatible : ∀ J, (T.mesh J).FaceToFace ∧ (T.mesh J).CompatibleMaps ∧ (T.mesh J).BoundaryFitted
  polynomial : ∀ J, (T.mesh J).PolynomialGeometryOn q
  regularCell : ∀ J i, RegularCellExtension ((T.mesh J).T i) q
  regularInverse : ∀ J i, ∃ U : Set (E d), IsOpen U ∧ ((T.mesh J).T i).cell ⊆ U ∧
    ContDiffOn ℝ (q+1) ((T.mesh J).T i).inverse U
  forwardNormBound : ∀ J u, ‖(lift J).forward.map u‖ ≤ G.transport*‖u‖
  inverseNormBound : ∀ J u, ‖(lift J).backward.map u‖ ≤ G.transport*‖u‖
  strongTransport : ∀ u : H01 Ω, Tendsto (fun J =>
    ‖H01_inclusion (T.inner J) ((lift J).forward.map u)-H01_inclusion ambientContains u‖)
      atTop (𝓝 0)
  supportOriginal : C.support ⊆ (Ω : Set (E d))
  supportFixed : ∀ J, ∀ x ∈ C.support, (lift J).forward.forward x = x
  globalHomeomorphism : ∀ J, E d ≃ₜ E d
  globalMap : ∀ J, (globalHomeomorphism J : E d → E d) = (lift J).forward.forward
  domainImage : ∀ J, (globalHomeomorphism J) '' (Ω : Set (E d)) =
    (T.domain J : Set (E d))
  seamsClosed : IsClosed seams
  seamsFixed : ∀ J, ∀ x ∈ seams, (lift J).forward.forward x = x
  boundaryNodes : ∀ J i s,
    (T.mesh J).physicalFace i s ⊆ frontier (T.domain J : Set (E d)) →
    ∀ a : Fin (d+1) → ℕ, (∑ t, a t) = q → (∀ t, t ∉ s → a t = 0) →
      ((T.mesh J).T i).forward ((q : ℝ)⁻¹ • ∑ t, (a t : ℝ) • (T.mesh J).vertices i t) ∈
        frontier (Ω : Set (E d))
  commonCharts : ∀ J, HasUniformLipschitzBoundary (T.domain J : Set (E d)) G.chartRadius G.chartSlope
  normalized : ∀ J, (T.mesh J).MetricBounds G.normalized
  displacement : ∀ J x, dist ((lift J).forward.forward x) x ≤
    G.comparison * (T.mesh J).maxDiameter^(q+1)
  lipschitz : ∀ J x y,
    dist ((lift J).forward.forward x-x) ((lift J).forward.forward y-y) ≤
      G.comparison * (T.mesh J).maxDiameter^q * dist x y
  normals : ∀ J, ∃ exceptional : Set (E d),
    (MeasureTheory.Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) exceptional = 0 ∧
    ∀ x ∈ frontier (Ω : Set (E d)) \ seams,
      let y := (lift J).forward.forward x
      y ∉ exceptional → ∃ n nJ : E d,
        IsOutwardNormal Ω x n ∧ IsOutwardNormal (T.domain J) y nJ ∧
        dist nJ n ≤ G.comparison*(T.mesh J).maxDiameter^q ∧
        ∀ p ∈ frontier (Ω : Set (E d)), dist y p = infDist y (frontier (Ω : Set (E d))) →
          ∃ np : E d, IsOutwardNormal Ω p np ∧
            dist nJ np ≤ G.comparison*(T.mesh J).maxDiameter^q
  forwardDerivatives : ∀ j, 1 ≤ j → j ≤ q →
    ∀ J i x, x ∈ ((T.mesh J).T i).refCell →
      ‖iteratedFDeriv ℝ j ((T.mesh J).T i).forward x‖ ≤
        G.forward j * Metric.diam ((T.mesh J).T i).cell ^ j
  inverseDerivatives : ∀ j, 1 ≤ j → j ≤ q+1 →
    ∀ J i x, x ∈ ((T.mesh J).T i).cell →
      ‖iteratedFDeriv ℝ j ((T.mesh J).T i).inverse x‖ ≤
        G.inverse j * (Metric.diam ((T.mesh J).T i).cell)^(-(j : ℝ))

variable {R : FixedRealization Ω} {seams : Set (E d)} {G : PolynomialGeometryConstants}
  {T : History Ω C H W β}

namespace Comparison
variable (A : Comparison T R seams G)

theorem maximum_nonneg (J : ℕ) : 0 ≤ (T.mesh J).maxDiameter :=
  (T.minimum_pos J).le.trans (T.mesh J).minDiameter_le_maxDiameter

/-- The density and Ritz arguments use only the common transport
hypotheses. Forget the sharp exponent after bounding the residual. -/
def withoutRates (A : Comparison T R seams G) : LimitComparison T R seams G where
  ambientContains := A.ambientContains
  unchanged := A.unchanged
  dense := A.dense
  lift := A.lift
  physicalCellImage := A.physicalCellImage
  compatible := A.compatible
  polynomial := A.polynomial
  regularCell := A.regularCell
  regularInverse := A.regularInverse
  forwardNormBound := A.forwardNormBound
  inverseNormBound := A.inverseNormBound
  strongTransport := A.strongTransport
  supportOriginal := A.supportOriginal
  supportFixed := A.supportFixed
  globalHomeomorphism := A.globalHomeomorphism
  globalMap := A.globalMap
  domainImage := A.domainImage
  seamsClosed := A.seamsClosed
  seamsFixed := A.seamsFixed
  boundaryNodes := A.boundaryNodes
  commonCharts := A.commonCharts
  normalized := A.normalized
  b j := ⟨G.comparison * (T.mesh j).maxDiameter^q,
    mul_nonneg G.comparison_pos.le (pow_nonneg (maximum_nonneg (T := T) j) _)⟩
  lipschitz := A.lipschitz

theorem pullAE (J : ℕ) (f g : E d → ℝ) (h : f =ᵐ[volume] g) :
    f ∘ (A.lift J).forward.inverse =ᵐ[volume] g ∘ (A.lift J).forward.inverse :=
  A.withoutRates.pullAE J f g h

include A in
theorem distances (J : ℕ) :
    hausdorffDist (frontier (T.domain J : Set (E d))) (frontier (Ω : Set (E d))) ≤
      G.comparison * (T.mesh J).maxDiameter^(q+1) ∧
    hausdorffDist (closure (T.domain J : Set (E d))) (closure (Ω : Set (E d))) ≤
      G.comparison * (T.mesh J).maxDiameter^(q+1) := by
  refine boundary_closure_rates (A.globalHomeomorphism J) (A.domainImage J)
    (mul_nonneg G.comparison_pos.le (pow_nonneg (maximum_nonneg (T := T) J) (q+1))) ?_
  intro x
  rw [show (A.globalHomeomorphism J) x = (A.lift J).forward.forward x from
    congrFun (A.globalMap J) x]
  exact A.displacement J x

def transport (A : Comparison T R seams G) (J : ℕ) :
    FullSpaceTransport R.mesh (T.mesh J) k where
  map := (A.lift J).forward.map
  forward := (A.lift J).forward.forward
  inverse := (A.lift J).forward.inverse
  forward_inverse := (A.lift J).forward.forward_inverse
  inverse_forward := (A.lift J).forward.inverse_forward
  representation := (A.lift J).forward.representation
  full_inclusion u := (A.lift J).forward.full_inclusion
    ⟨u.val, (A.unchanged J).fullSpace_le k u.property⟩

theorem left (J : ℕ) (u : H01 Ω) :
    (A.lift J).backward.map ((A.lift J).forward.map u) = u :=
  DFunLike.congr_fun (A.lift J).leftInverse u

theorem right (J : ℕ) (u : H01 (T.domain J)) :
    (A.lift J).forward.map ((A.lift J).backward.map u) = u :=
  DFunLike.congr_fun (A.lift J).rightInverse u

theorem back (J : ℕ) (u : H01 (T.domain J)) :
    H01_value Ω ((A.lift J).backward.map u) =ᵐ[volume]
      (H01_value (T.domain J) u) ∘ (A.lift J).forward.forward := by
  rw [← (A.lift J).physicalForward]
  exact (A.lift J).backward.representation u

def betweenStages (A : Comparison T R seams G) (i j : ℕ) (hij : i ≤ j) :
    FullSpaceTransport (T.mesh i) (T.mesh j) k where
  map := (A.lift j).forward.map.comp (A.lift i).backward.map
  forward := (A.lift j).forward.forward ∘ (A.lift i).forward.inverse
  inverse := (A.lift i).forward.forward ∘ (A.lift j).forward.inverse
  forward_inverse x := by
    simp only [Function.comp_apply,(A.lift i).forward.inverse_forward,
      (A.lift j).forward.forward_inverse]
  inverse_forward x := by
    simp only [Function.comp_apply,(A.lift j).forward.inverse_forward,
      (A.lift i).forward.forward_inverse]
  representation u := ((A.lift j).forward.representation ((A.lift i).backward.map u)).trans
    (A.pullAE j _ _ (A.back i u))
  full_inclusion u := (A.lift j).forward.full_inclusion
    ⟨(A.lift i).backward.map u.val, (T.referenceNested i j hij).fullSpace_le Ω
      ((A.lift i).backward.full_inclusion u)⟩

theorem compose (i j l : ℕ) (hij : i ≤ j) (hjl : j ≤ l) :
    (A.betweenStages i l (hij.trans hjl)).map =
      (A.betweenStages j l hjl).map.comp (A.betweenStages i j hij).map := by
  apply ContinuousLinearMap.ext
  intro u
  exact congrArg (A.lift l).forward.map (A.left j ((A.lift i).backward.map u)).symm

/-- A *single* reference approximant suffices. Eventual approximation
comes from actual nesting and strong transport on that fixed function. -/
theorem approximate (u : H01 Ω) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ J in atTop, ∃ v : extendedTrial (T.domain J) B (T.inner J) ((T.mesh J).pkStage k).V,
      ‖H01_inclusion A.ambientContains u - (v : H01 B)‖ < ε := by
  exact A.withoutRates.approximate u ε he

theorem convergence (hd : 2 ≤ d) (u : H01 Ω) :
    Tendsto (fun J => ‖H01_gradient B (H01_inclusion A.ambientContains u -
      ((T.mesh J).pkStage k).ambientRitz B (T.inner J) hd (H01_inclusion A.ambientContains u))‖)
      atTop (𝓝 0) := by
  exact A.withoutRates.convergence hd u

end Comparison
end RitzPk.Completion.Public.PolynomialHistory
