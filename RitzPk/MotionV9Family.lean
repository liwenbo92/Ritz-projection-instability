import RitzPk.MotionV9Series
noncomputable section
set_option autoImplicit false
namespace RitzPk.MotionV09
open RitzMain.Analysis.Sobolev Set Filter Completion Completion.Public Completion.Inputs
open scoped Topology Distributions NNReal
variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {α : ℝ}
  {hd : 2 ≤ d} {C : StructuralConstants d Ω} {M : ℕ → MappedMesh Ω}
  {ell Λ ν : ℝ} {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}

theorem finite (hd : 2 ≤ d) (hd3 : 3 ≤ d) (hm : 1 ≤ m)
    (P : CellwisePresentation Ω m) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω)
      (J : SourcePlan d k) (D : ℝ → ℝ),
    (∀ β, 0 < D β) ∧ ∀ ell : ℝ, 0 < ell →
    ∃ A B : ℕ → ℝ, (∀ r, 0 < A r ∧ 0 < B r) ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
      (X : DirectRegularFullExtras P.initial m k hd C ell Λ ν F G)
      (V₀ : MovingPlacement k C hd X.mesh),
      Same F V₀ ∧ V₀.plan = J ∧
      GenerationEstimates hd X.mesh (fun j => (V₀.packet.cert j).input) ell Λ ν
        (J.catalogue.signal/J.catalogue.reaction) J.catalogue.growth (2*C.sourceEnergy) k ∧
      UniformTransportBounds X.toRegularTransportExtras ∧
      InitialModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      InterstageModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      (∀ β, VolumeExponent P.initial β →
        InitialPowerRates X.toRegularTransportExtras β (D β) ∧
        InterstagePowerRates X.toRegularTransportExtras β (D β)) ∧
      ChartPowers X.mesh m ell A B ∧ MappedSequence F X.mesh (fun j => (V₀.packet.cert j).input) := by
  obtain ⟨G,C,J,D,hD,go⟩ := fixedInputsSupplied hd hd3 hm P k hk
  refine ⟨G,C,J,D,hD,?_⟩
  intro ell hell
  obtain ⟨A₁,B,hp,h⟩ := go ell hell
  refine ⟨A₁,B,hp,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,W,hplan,hg,ht₁,ht₂,ht₃,ht₄,hc,hs⟩ := h Λ ν hΛ hν
  exact ⟨F,X,W,same W X.stage hs,hplan,hg,ht₁,ht₂,ht₃,ht₄,hc,hs⟩

theorem holder (hd : 2 ≤ d) (hd3 : 3 ≤ d) (hm : 1 ≤ m)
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
      Same F V₀ ∧ V₀.plan = J ∧
      GenerationEstimates hd X.mesh (fun j => (V₀.packet.cert j).input) ell Λ ν
        (J.catalogue.signal/J.catalogue.reaction) J.catalogue.growth (2*C.sourceEnergy) k ∧
      UniformTransportBounds X.toRegularTransportExtras ∧
      InitialModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      InterstageModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      (∀ β, VolumeExponent P.initial β →
        InitialPowerRates X.toRegularTransportExtras β (D β) ∧
        InterstagePowerRates X.toRegularTransportExtras β (D β)) ∧
      HolderChartPowers X.mesh m α ell A B U V ∧ MappedSequence F X.mesh (fun j => (V₀.packet.cert j).input) := by
  obtain ⟨G,C,J,D,hD,go⟩ := fixedInputsSuppliedHolder hd hd3 hm P ha ha' hf k hk
  refine ⟨G,C,J,D,hD,?_⟩
  intro ell hell
  obtain ⟨A₁,B,U,V,hp,h⟩ := go ell hell
  refine ⟨A₁,B,U,V,hp,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,W,hmap,hweak,hplan,hg,ht₁,ht₂,ht₃,ht₄,hc,hs⟩ := h Λ ν hΛ hν
  exact ⟨F,X,W,hmap,hweak,same W X.stage hs,hplan,hg,ht₁,ht₂,ht₃,ht₄,hc,hs⟩

theorem smooth (hd : 2 ≤ d) (hd3 : 3 ≤ d)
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
      Same F V₀ ∧ V₀.plan = J ∧
      GenerationEstimates hd X.mesh (fun j => (V₀.packet.cert j).input) ell Λ ν
        (J.catalogue.signal/J.catalogue.reaction) J.catalogue.growth (2*C.sourceEnergy) k ∧
      UniformTransportBounds X.toRegularTransportExtras ∧
      InitialModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      InterstageModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      (∀ β, VolumeExponent P.initial β →
        InitialPowerRates X.toRegularTransportExtras β (D β) ∧
        InterstagePowerRates X.toRegularTransportExtras β (D β)) ∧
      (∀ m, ChartPowers X.mesh m ell A B) ∧ MappedSequence F X.mesh (fun j => (V₀.packet.cert j).input) := by
  obtain ⟨G,C,J,D,hD,go⟩ := fixedInputsSuppliedSmooth hd hd3 P ht k hk
  refine ⟨G,C,J,D,hD,?_⟩
  intro ell hell
  obtain ⟨A₁,B,hp,h⟩ := go ell hell
  refine ⟨A₁,B,hp,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,W,hsmooth,hplan,hg,ht₁,ht₂,ht₃,ht₄,hc,hs⟩ := h Λ ν hΛ hν
  exact ⟨F,X,W,hsmooth,same W X.stage hs,hplan,hg,ht₁,ht₂,ht₃,ht₄,hc,hs⟩

end RitzPk.MotionV09
