import RitzPk.MovingLocal
import RitzPk.SharpHolder

/-!
# Fixed inputs on a directly transported atlas

The old derivative modulus refers to the supplied volume parametrization.
In each theorem the same physical family serves all coefficient sequences
and all the allowed input exponents. The top exponent of the boundary,
when supplied, is independent of the choice of input exponent.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set Filter Completion Completion.Public
open scoped Topology Distributions NNReal
variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {α : ℝ}

namespace SuppliedSmooth

theorem joint_local (hd : 2 ≤ d) (hd3 : 3 ≤ d) (R : FixedRealization Ω) (ht : SmoothTraces R)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) 1) (hk : 1 ≤ k) :
    ∃ a b : ℝ, 0 < b ∧ ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω)
      (J : SourcePlan d k),
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (X : LocalReconstruction R 1 F G a b) (V : MovingPlacement k C hd X.mesh),
        V.plan = J ∧ EveryGrade X.mesh Λ ν ∧
        (∀ j, (F.source j : E d → ℝ) = (V.packet.family.source j : E d → ℝ)) ∧
        (∀ j, (X.mesh j).maxDiameter ≤ 1) ∧
        (∀ j i, Nonempty (SmoothCellGeometry ((X.mesh j).T i))) ∧
        (∀ m, Nonempty (NormalizedRegularMaps X.mesh m G)) := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1 := ⟨d-1,by omega⟩
  obtain ⟨P,rfl,hg⟩ := ht.closedFaces
  exact RegularPhysical.Moving.Direct.smooth_local hd hd3 P hg reg hk

end SuppliedSmooth

set_option maxHeartbeats 2400000 in
theorem fixedInputsSupplied (hd : 2 ≤ d) (hd3 : 3 ≤ d) (hm : 1 ≤ m)
    (P : CellwisePresentation Ω m) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω)
      (J : SourcePlan d k) (D : ℝ → ℝ),
    (∀ β, 0 < D β) ∧ ∀ ell : ℝ, 0 < ell →
    ∃ A B : ℕ → ℝ, (∀ r, 0 < A r ∧ 0 < B r) ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
      (X : DirectRegularFullExtras P.initial m k hd C ell Λ ν F G)
      (V₀ : MovingPlacement k C hd X.mesh),
      V₀.plan = J ∧
      GenerationEstimates hd X.mesh (fun j => (V₀.packet.cert j).input) ell Λ ν
        (J.catalogue.signal/J.catalogue.reaction) J.catalogue.growth (2*C.sourceEnergy) k ∧
      UniformTransportBounds X.toRegularTransportExtras ∧
      InitialModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      InterstageModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      (∀ β, VolumeExponent P.initial β →
        InitialPowerRates X.toRegularTransportExtras β (D β) ∧
        InterstagePowerRates X.toRegularTransportExtras β (D β)) ∧
      ChartPowers X.mesh m ell A B ∧ MappedSequence F X.mesh (fun j => (V₀.packet.cert j).input) := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1 := ⟨d-1,by omega⟩
  obtain ⟨a,b,hb,G,C,J,h⟩ := RegularPhysical.Moving.Direct.finite_local hd hd3 P.faces hm P.regularCell hk
  obtain ⟨L,hL,huse⟩ := LocalReconstruction.layers hd P.initial C hb
  let G' := G.setLayer L hL
  obtain ⟨D,hD,hdiff⟩ := volumeExponentBudget P.initial G'
  refine ⟨G',C,J,D,hD,?_⟩
  intro ell hell
  obtain ⟨A,B,hAB,hpow⟩ := sharpChartPowers (by omega : 0 < n+1) G' ell hell
  refine ⟨A,B,hAB,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,Q,V₀,hJ,hgr,hsame,hs⟩ := h ell hell Λ ν hΛ hν
  obtain ⟨V,hV⟩ := huse Q
  let T := Q.complete hL V hV
  let X := T.direct hm hk P.regularCell
  have hW := V₀.literal_sources (F := F) hsame X.approximation X.gradientConvergence
    X.H01Convergence X.stage
  subst J
  have hgen := V₀.packet.generations hW hgr
  have hmono := volumeVariation_monotone P.initial (m := 1) le_rfl P.regularCell
  have ht := X.interstageRates
  rw [X.modulus_eq_original] at ht
  exact ⟨F,X,V₀,rfl,hgen,T.uniformTransportBounds hk,T.initialModulusRates hk hmono (le_refl _),
    ht,fun β hβ => T.powers hk P.regularCell hs (hdiff β hβ),hpow X.mesh X.normalized,hW⟩

set_option maxHeartbeats 2400000 in
theorem fixedInputsSuppliedHolder (hd : 2 ≤ d) (hd3 : 3 ≤ d) (hm : 1 ≤ m)
    (P : CellwisePresentation Ω m) (ha : 0 < α) (ha' : α ≤ 1)
    (hf : P.HolderTraces α) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω)
      (J : SourcePlan d k) (D : ℝ → ℝ),
    (∀ β, 0 < D β) ∧ ∀ ell : ℝ, 0 < ell →
    ∃ A B U V : ℕ → ℝ, (∀ r, 0 < A r ∧ 0 < B r ∧ 0 < U r ∧ 0 < V r) ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
      (X : DirectRegularFullExtras P.initial m k hd C ell Λ ν F G)
      (V₀ : MovingPlacement k C hd X.mesh),
      Nonempty (NormalizedHolderMaps X.mesh m α G) ∧
      (m = 1 → α = 1 → Nonempty (WeakSecondFamily X.mesh G)) ∧
      V₀.plan = J ∧
      GenerationEstimates hd X.mesh (fun j => (V₀.packet.cert j).input) ell Λ ν
        (J.catalogue.signal/J.catalogue.reaction) J.catalogue.growth (2*C.sourceEnergy) k ∧
      UniformTransportBounds X.toRegularTransportExtras ∧
      InitialModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      InterstageModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      (∀ β, VolumeExponent P.initial β →
        InitialPowerRates X.toRegularTransportExtras β (D β) ∧
        InterstagePowerRates X.toRegularTransportExtras β (D β)) ∧
      HolderChartPowers X.mesh m α ell A B U V ∧ MappedSequence F X.mesh (fun j => (V₀.packet.cert j).input) := by
  obtain ⟨n,rfl⟩ : ∃ n, d = n+1 := ⟨d-1,by omega⟩
  obtain ⟨H,hH,htr⟩ := SuppliedHolder.traces P hf
  obtain ⟨a,b,hb,G,C,J,h⟩ := RegularPhysical.Moving.Direct.holder_local hd hd3 P.faces hm
    P.regularCell ha ha' hH htr hk
  obtain ⟨L,hL,huse⟩ := LocalReconstruction.layers hd P.initial C hb
  let G' := G.setLayer L hL
  obtain ⟨D,hD,hdiff⟩ := volumeExponentBudget P.initial G'
  refine ⟨G',C,J,D,hD,?_⟩
  intro ell hell
  obtain ⟨A,B,U,V,hAB,hpow⟩ := sharpHolderChartPowers (by omega : 0 < n+1) G' ell hell
  refine ⟨A,B,U,V,hAB,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,Q,V₀,hJ,hgr,hsame,hs,⟨N⟩⟩ := h ell hell Λ ν hΛ hν
  obtain ⟨V,hV⟩ := huse Q
  let T := Q.complete hL V hV
  let X := T.direct hm hk P.regularCell
  let Y : NormalizedHolderMaps X.mesh m α G' := ⟨X.normalized,N.forwardHolder,N.inverseHolder⟩
  have hw : m = 1 → α = 1 → Nonempty (WeakSecondFamily X.mesh G') := by
    intro h1 hα
    subst m
    subst α
    exact Y.weakSecondFamily
  have hW := V₀.literal_sources (F := F) hsame X.approximation X.gradientConvergence
    X.H01Convergence X.stage
  subst J
  have hgen := V₀.packet.generations hW hgr
  have hmono := volumeVariation_monotone P.initial (m := 1) le_rfl P.regularCell
  have ht := X.interstageRates
  rw [X.modulus_eq_original] at ht
  exact ⟨F,X,V₀,⟨Y⟩,hw,rfl,hgen,T.uniformTransportBounds hk,T.initialModulusRates hk hmono (le_refl _),
    ht,fun β hβ => T.powers hk P.regularCell hs (hdiff β hβ),hpow hm ha ha' X.mesh Y,hW⟩

set_option maxHeartbeats 2400000 in
theorem fixedInputsSuppliedSmooth (hd : 2 ≤ d) (hd3 : 3 ≤ d)
    (P : CellwisePresentation Ω 1) (ht : SmoothTraces P.initial)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω)
      (J : SourcePlan d k) (D : ℝ → ℝ),
    (∀ β, 0 < D β) ∧ ∀ ell : ℝ, 0 < ell →
    ∃ A B : ℕ → ℝ, (∀ r, 0 < A r ∧ 0 < B r) ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
      (X : DirectRegularFullExtras P.initial 1 k hd C ell Λ ν F G)
      (V₀ : MovingPlacement k C hd X.mesh),
      Nonempty (SmoothOnStages X.toRegularTransportExtras G) ∧
      V₀.plan = J ∧
      GenerationEstimates hd X.mesh (fun j => (V₀.packet.cert j).input) ell Λ ν
        (J.catalogue.signal/J.catalogue.reaction) J.catalogue.growth (2*C.sourceEnergy) k ∧
      UniformTransportBounds X.toRegularTransportExtras ∧
      InitialModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      InterstageModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      (∀ β, VolumeExponent P.initial β →
        InitialPowerRates X.toRegularTransportExtras β (D β) ∧
        InterstagePowerRates X.toRegularTransportExtras β (D β)) ∧
      (∀ m, ChartPowers X.mesh m ell A B) ∧ MappedSequence F X.mesh (fun j => (V₀.packet.cert j).input) := by
  obtain ⟨a,b,hb,G,C,J,h⟩ := SuppliedSmooth.joint_local hd hd3 P.initial ht P.regularCell hk
  obtain ⟨L,hL,huse⟩ := LocalReconstruction.layers hd P.initial C hb
  let G' := G.setLayer L hL
  obtain ⟨D,hD,hdiff⟩ := volumeExponentBudget P.initial G'
  refine ⟨G',C,J,D,hD,?_⟩
  intro ell hell
  obtain ⟨A,B,hAB,hpow⟩ := sharpChartPowers (by omega : 0 < d) G' ell hell
  refine ⟨A,B,hAB,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,Q,V₀,hJ,hgr,hsame,hs,hsm,hN⟩ := h ell hell Λ ν hΛ hν
  obtain ⟨V,hV⟩ := huse Q
  let T := Q.complete hL V hV
  let X := T.direct le_rfl hk P.regularCell
  let N (m : ℕ) := Classical.choice (hN m)
  let Y := SmoothOnStages.ofGeometry X (fun j i => Classical.choice (hsm j i))
    (fun m => ⟨(N m).forwardRegular,(N m).inverseRegular,(N m).metric,
      (N m).jacobian,(N m).forwardBound,(N m).inverseBound⟩)
  have hW := V₀.literal_sources (F := F) hsame X.approximation X.gradientConvergence
    X.H01Convergence X.stage
  subst J
  have hgen := V₀.packet.generations hW hgr
  have hmono := volumeVariation_monotone P.initial (m := 1) le_rfl P.regularCell
  have hbetween := X.interstageRates
  rw [X.modulus_eq_original] at hbetween
  exact ⟨F,X,V₀,⟨Y⟩,rfl,hgen,T.uniformTransportBounds hk,T.initialModulusRates hk hmono (le_refl _),
    hbetween,fun β hβ => T.powers hk P.regularCell hs (hdiff β hβ),
    fun m => hpow X.mesh (Y.normalizedEveryOrder m),hW⟩

end RitzPk
