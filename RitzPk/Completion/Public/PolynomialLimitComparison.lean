import RitzPk.Completion.Public.PolynomialImages
import RitzPk.Completion.Public.PolynomialFamily
import RitzPk.Completion.Geometry.Approximation

/-! A full comparison without a power rate. This separates the AE
pullback budget needed by the cocycle from convergence of that budget,
which is needed to deduce strong transport on compact tests. The final
Galerkin argument uses only one approximant in the original domain. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter Metric MeasureTheory
open scoped Topology Classical ENNReal Distributions NNReal

variable {d k q start gap : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
  {err : ℝ → ℝ} {H : PersistentHistoryConstants d k} {C : StructuralConstants d B}
  {W : Levels q err start gap} {β : ℝ}

structure LimitComparison (T : History Ω C H W β) (R : FixedRealization Ω)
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
  b : ℕ → ℝ≥0
  lipschitz : ∀ J x y,
    dist ((lift J).forward.forward x-x) ((lift J).forward.forward y-y) ≤ (b J : ℝ)*dist x y

variable {R : FixedRealization Ω} {seams : Set (E d)} {G : PolynomialGeometryConstants}
  {T : History Ω C H W β}

namespace LimitComparison
variable (A : LimitComparison T R seams G)

theorem pullAE (J : ℕ) (f g : E d → ℝ) (h : f =ᵐ[volume] g) :
    f ∘ (A.lift J).forward.inverse =ᵐ[volume] g ∘ (A.lift J).forward.inverse :=
  pullback_of_residual (A.lift J).forward
    (A.b J).coe_nonneg
    (A.lipschitz J) f g h

def transport (A : LimitComparison T R seams G) (J : ℕ) :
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

def betweenStages (A : LimitComparison T R seams G) (i j : ℕ) (hij : i ≤ j) :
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
  obtain ⟨i,v,hv⟩ := A.dense u _ (half_pos he)
  filter_upwards [eventually_ge_atTop i,(A.strongTransport (show H01 Ω from v.val)).eventually
    (gt_mem_nhds (half_pos he))] with J hi hJ
  have hm := (T.referenceNested i J hi).fullSpace_le Ω v.property
  let w := (A.lift J).forward.map (show H01 Ω from v.val)
  have hw : w ∈ ((T.mesh J).pkStage k).V := (A.lift J).forward.full_inclusion ⟨v.val,hm⟩
  refine ⟨⟨H01_inclusion (T.inner J) w, w,hw,rfl⟩,?_⟩
  let I := H01_inclusion A.ambientContains
  change ‖I u - H01_inclusion (T.inner J) w‖ < ε
  have h1 : ‖I u - I v.val‖ < ε/2 := by rw [← map_sub, I.norm_map]; exact hv
  have h2 : ‖I v.val - H01_inclusion (T.inner J) w‖ < ε/2 := by
    rw [norm_sub_rev]; exact hJ
  have ht := dist_triangle (I u) (I v.val) (H01_inclusion (T.inner J) w)
  simp only [dist_eq_norm] at ht
  exact ht.trans_lt (by linarith)

theorem convergence (hd : 2 ≤ d) (u : H01 Ω) :
    Tendsto (fun J => ‖H01_gradient B (H01_inclusion A.ambientContains u -
      ((T.mesh J).pkStage k).ambientRitz B (T.inner J) hd (H01_inclusion A.ambientContains u))‖)
      atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (A.approximate u ε hε)
  refine ⟨N,?_⟩
  intro J hJ
  obtain ⟨v,hv⟩ := hN J hJ
  have hb := @innerFiniteTrialRitz_best_approximation d (T.domain J) B (T.inner J)
    ((T.mesh J).pkStage k).V ((T.mesh J).pkStage k).finite hd ((T.mesh J).pkStage k).bounded (H01_inclusion A.ambientContains u) v
  have h : ‖H01_gradient B (H01_inclusion A.ambientContains u -
      ((T.mesh J).pkStage k).ambientRitz B (T.inner J) hd
        (H01_inclusion A.ambientContains u))‖ < ε :=
    hb.trans_lt ((Geometry.gradient_le_graph_norm B _).trans_lt hv)
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)] using h

variable {ell Λ ν : ℝ}

def extras (A : LimitComparison T R seams G) (S : Ready H β start gap) (hd : 2 ≤ d)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) (paid : W.Paid (charge H Λ ν) ν H.rho) :
    MovingPolynomialExtras Ω B q k hd C ell Λ ν (T.family S hd hell hΛ hν paid) where
  ambientContains := A.ambientContains
  original := R
  mesh := T.mesh
  stage_eq _ := rfl
  compatible := A.compatible
  polynomial := A.polynomial
  regularCell := A.regularCell
  regularInverse := A.regularInverse
  transport := A.transport
  backTransport J := (A.lift J).backward.map
  backRepresentation := A.back
  transport_leftInverse := A.left
  transport_rightInverse := A.right
  transportNormBound := G.transport
  transportNormBound_pos := G.transport_pos
  forwardNormBound := A.forwardNormBound
  inverseNormBound := A.inverseNormBound
  strongTransport := A.strongTransport
  supportOriginal := A.supportOriginal
  supportFixed := A.supportFixed
  globalHomeomorphism := A.globalHomeomorphism
  globalMap := A.globalMap
  domainImage := A.domainImage
  originalSeams := seams
  seamsClosed := A.seamsClosed
  seamsFixed := A.seamsFixed
  boundaryNodes := A.boundaryNodes
  chartRadius := G.chartRadius
  chartSlope := G.chartSlope
  commonCharts := A.commonCharts
  normalizedBound := G.normalized
  normalizedBound_pos := G.normalized_pos
  normalized := A.normalized
  interstage := A.betweenStages
  cocycle := A.compose
  fixedGradientConvergence := A.convergence hd

end LimitComparison

end RitzPk.Completion.Public.PolynomialHistory
