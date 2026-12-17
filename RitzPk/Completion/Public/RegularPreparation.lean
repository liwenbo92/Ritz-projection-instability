import RitzPk.Completion.Public.RegularFreezing

/-! Rebase the same physical hierarchy on the original mesh. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal Classical
variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ} {R : FixedRealization Ω}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} {G : RegularGeometryConstants}

structure CoreContinuation (S : RegularRealization Ω m)
    (K : AffineRealizationReservoir S.toFixedRealization) (a : ℝ)
    (k : ℕ) (hd : 2 ≤ d) (C : StructuralConstants d Ω) (ell Λ ν : ℝ)
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) (G : RegularGeometryConstants)
    extends DirectRegularFullExtras S.toFixedRealization m k hd C ell Λ ν F G where
  fixedCore : CoreTransportFixes toRegularTransportExtras K
  quadratic : 2 ≤ m → InterstagePowerRates toRegularTransportExtras 1 G.transport
  valueAll : ∀ J x, x ∈ (Ω : Set (E d)) →
    dist ((initial J).forward x) x ≤
      a*(mesh J).maxDiameter*oldDerivativeModulus S.toFixedRealization (a*(mesh J).maxDiameter)
  lipAll : ∀ J x, x ∈ (Ω : Set (E d)) → ∀ y ∈ (Ω : Set (E d)),
    dist ((initial J).forward x-x) ((initial J).forward y-y) ≤
      a*oldDerivativeModulus S.toFixedRealization (a*(mesh J).maxDiameter)*dist x y

namespace CoreContinuation
variable {S : RegularRealization Ω m} {K : AffineRealizationReservoir S.toFixedRealization}
  {a : ℝ} (D : CoreContinuation S K a k hd C ell Λ ν F G)

def standard : StandardRegularExtras S.toFixedRealization m k hd C ell Λ ν F G
    (oldDerivativeModulus S.toFixedRealization) where
  toDirectRegularExtras := D.toDirectRegularExtras
  normalized := D.normalized
  fixed := ⟨D.geometry,fun J x hx => D.fixedCore.initial J x (D.fixedCore.support hx),
    fun i j hij x hx => D.fixedCore.interstage i j hij x (D.fixedCore.support hx)⟩
  interstageModulus := by
    have h := D.interstageRates
    rw [D.modulus_eq_original] at h
    exact h
  secondOrderRate := D.quadratic
  rateConstant_le := D.rateConstant_le
  layerConstant_le := D.layerConstant_le

theorem uniform_limit (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in atTop, ∀ x ∈ (Ω : Set (E d)), dist ((D.initial J).forward x) x < ε := by
  have hs : Tendsto (fun J => a*(D.mesh J).maxDiameter) atTop (𝓝 0) := by
    simpa only [mul_zero] using D.toRegularTransportExtras.mesh_tends_zero.const_mul a
  have hw := (volumeVariation_tends_zero _ hm S.regularCell).comp hs
  filter_upwards [(hs.mul hw).eventually (gt_mem_nhds
    (show (0:ℝ)*0 < ε by simpa using hε))] with J hJ
  exact fun x hx => (D.valueAll J x hx).trans_lt hJ

end CoreContinuation

namespace FrozenStage
variable (B : FrozenStage R m) (hm : 1 ≤ m) (a : ℕ → ℝ) (ha : ∀ r, 0 < a r)
    (D : CoreContinuation B.base B.core (a k) k hd C ell Λ ν F G)

def composite (J : ℕ) : FullSpaceTransport R.mesh (D.mesh J) k :=
  RegularTransfer.comp (D.initial J) ((B.preparation hm a ha).transport k)
    (Classical.choose_spec (D.geometry.initialBiLipschitz J)).1

def rebase : RegularTransportExtras R m k hd C ell Λ ν F where
  mesh := D.mesh
  stage := D.stage
  compatible := D.compatible
  regular := D.regular
  layer := D.layer
  initial := B.composite hm a ha D
  interstage := D.interstage
  cocycle := D.cocycle
  initialCocycle i j hij := by
    apply ContinuousLinearMap.ext
    intro u
    exact DFunLike.congr_fun (D.initialCocycle i j hij)
      (((B.preparation hm a ha).transport k).map u)
  interstageForwardId := D.interstageForwardId
  interstageForwardCocycle := D.interstageForwardCocycle
  initialForwardCocycle i j hij x := D.initialForwardCocycle i j hij (B.step.forward x)
  approximation := D.approximation
  gradientConvergence := D.gradientConvergence
  H01Convergence := D.H01Convergence

theorem rebase_geometry : RegularTransportGeometry (B.rebase hm a ha D) := {
  initialSubdivision J := by
    obtain ⟨T⟩ := D.geometry.initialSubdivision J
    exact ⟨B.subdivision.trans T⟩
  interstageSubdivision := D.geometry.interstageSubdivision
  initialBiLipschitz J := by
    obtain ⟨L,hL,hi⟩ := D.geometry.initialBiLipschitz J
    refine ⟨L*B.L,hL.comp B.lip,?_⟩
    change LipschitzWith (L * B.L) (B.step.inverse ∘ (D.initial J).inverse)
    rw [mul_comm L B.L]
    exact B.invLip.comp hi
  interstageBiLipschitz := D.geometry.interstageBiLipschitz
  initialOutside J x hx := by
    change (D.initial J).forward (B.step.forward x) = x
    rw [B.outside x hx,D.geometry.initialOutside J x hx]
  interstageOutside := D.geometry.interstageOutside
  initialDomain J := by
    change ((D.initial J).forward ∘ B.step.forward) '' (Ω : Set (E d)) = _
    rw [Set.image_comp,B.image,D.geometry.initialDomain]
  interstageDomain := D.geometry.interstageDomain
  initialBoundary J x hx := by
    change (D.initial J).forward (B.step.forward x) = x
    rw [B.boundary x hx,D.geometry.initialBoundary J x hx]
  interstageBoundary := D.geometry.interstageBoundary
}

def preparedExtras : PreparedRegularExtras R m (B.preparation hm a ha) k hd C ell Λ ν F where
  toRegularTransportExtras := B.rebase hm a ha D
  laterFromPrepared := D.initial
  factorization _ := rfl
  factorizationForward _ _ := rfl
  limitPreparation ε hε := by
    filter_upwards [D.uniform_limit hm hε] with J hJ
    intro x hx
    apply hJ (B.step.forward x)
    have hi := mem_image_of_mem B.step.forward hx
    rw [B.image] at hi
    exact hi
  supportInReservoir := D.fixedCore.support
  laterReservoirFixed := D.fixedCore.initial
  interstageReservoirFixed := D.fixedCore.interstage
  initialPiecewiseC1 J := by
    let H := B.rebase_geometry hm a ha D
    obtain ⟨T⟩ := H.initialSubdivision J
    obtain ⟨_,_,hi⟩ := H.initialBiLipschitz J
    exact T.pieces (R := R) ((B.rebase hm a ha D).initial J).inverse_forward hi (D.regular J) hm
  interstagePiecewiseCm := D.interstagePiecewiseCm
  preparedValueRate := D.valueAll
  preparedLipschitzRate := D.lipAll

def preparedFull : PreparedRegularFullExtras R m (B.preparation hm a ha) k hd C ell Λ ν F G where
  toPreparedRegularExtras := B.preparedExtras hm a ha D
  normalized := D.normalized
  geometry := B.rebase_geometry hm a ha D
  laterSubdivision := D.geometry.initialSubdivision
  laterBiLipschitz := D.geometry.initialBiLipschitz
  laterOutside := D.geometry.initialOutside
  laterBoundary := D.geometry.initialBoundary
  interstageRates := by
    have h := D.interstageRates
    rw [D.modulus_eq_original] at h
    exact ⟨h.value,h.lipschitz,h.inverseValue,h.inverseLipschitz⟩
  secondOrderRates h := by
    have hp := D.quadratic h
    exact ⟨hp.value,hp.lipschitz,hp.inverseValue,hp.inverseLipschitz⟩
  laterInverseValue := by
    have h := D.initialInverseValue
    rw [D.modulus_eq_original] at h
    exact h
  laterInverseLipschitz := by
    have h := D.initialInverseLipschitz
    rw [D.modulus_eq_original] at h
    exact h
  layerConstant_le := D.layerConstant_le

end FrozenStage
end RitzPk.Completion.Public
