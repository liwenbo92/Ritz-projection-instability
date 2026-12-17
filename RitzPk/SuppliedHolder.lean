import RitzPk.SuppliedHolderRule

/-!
# Direct Hölder transport on supplied meshes

The face exponent controls the output charts, including both seminorms.
The volume derivative determines the displacement rates. All admissible
volume exponents use one and the same sequence, with a budget chosen
before grading. Continuous second derivatives are not presumed at the
weak endpoint.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set Filter Completion Completion.Public
open scoped Topology Distributions NNReal
variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)} {α : ℝ}

def VolumeExponent (R : FixedRealization Ω) (β : ℝ) : Prop :=
  0 < β ∧ β ≤ 1 ∧ ∀ i, TopDerivativeHolder 1 β (R.mesh.T i).forward (R.mesh.T i).refCell

theorem volumeExponentBudget (R : FixedRealization Ω) (G : RegularGeometryConstants) :
    ∃ D : ℝ → ℝ, (∀ β, 0 < D β) ∧
      ∀ β, VolumeExponent R β → ScaledDerivativePower R G.transport β (D β) := by
  have h (β : ℝ) : ∃ B : ℝ, 0 < B ∧
      (VolumeExponent R β → ScaledDerivativePower R G.transport β B) := by
    by_cases he : VolumeExponent R β
    · obtain ⟨B,hB,h⟩ := scaledDerivativePower_first R G.transport_pos he.1 he.2.1 he.2.2
      exact ⟨B,G.transport_pos.trans_le hB,fun _ => h⟩
    · exact ⟨1,one_pos,fun h => (he h).elim⟩
  choose D hD hb using h
  exact ⟨D,hD,hb⟩

theorem strongInstabilitySuppliedHolder (hd : 2 ≤ d) (hm : 1 ≤ m)
    (P : CellwisePresentation Ω m) (ha : 0 < α) (ha' : α ≤ 1)
    (hf : P.HolderTraces α) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω) (D : ℝ → ℝ),
    (∀ β, 0 < D β) ∧ ∀ ell : ℝ, 0 < ell →
    ∃ A B : ℕ → ℝ, (∀ r, 0 < A r ∧ 0 < B r) ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
      (X : DirectRegularFullExtras P.initial m k hd C ell Λ ν F G)
      (W : ℕ → TestFunction Ω ℝ ⊤),
      Nonempty (NormalizedHolderMaps X.mesh m α G) ∧
      (m = 1 → α = 1 → Nonempty (WeakSecondFamily X.mesh G)) ∧
      UniformTransportBounds X.toRegularTransportExtras ∧
      InitialModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      InterstageModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      (∀ β, VolumeExponent P.initial β →
        InitialPowerRates X.toRegularTransportExtras β (D β) ∧
        InterstagePowerRates X.toRegularTransportExtras β (D β)) ∧
      ChartPowers X.mesh m ell A B ∧ MappedSequence F X.mesh W := by
  obtain ⟨a,b,hb,G,C,h⟩ := SuppliedHolder.direct_local hd hm P ha ha' hf hk
  obtain ⟨L,hL,huse⟩ := LocalReconstruction.layers hd P.initial C hb
  let G' := G.setLayer L hL
  obtain ⟨D,hD,hdiff⟩ := volumeExponentBudget P.initial G'
  refine ⟨G',C,D,hD,?_⟩
  intro ell hell
  obtain ⟨A,B,hAB,hpow⟩ := sharpChartPowers (by omega : 0 < d) G' ell hell
  refine ⟨A,B,hAB,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,Q,hs,⟨N⟩⟩ := h ell hell Λ ν hΛ hν
  obtain ⟨V,hV⟩ := huse Q
  let T := Q.complete hL V hV
  let X := T.direct hm hk P.regularCell
  let Y : NormalizedHolderMaps X.mesh m α G' := ⟨X.normalized,N.forwardHolder,N.inverseHolder⟩
  have hw : m = 1 → α = 1 → Nonempty (WeakSecondFamily X.mesh G') := by
    intro h1 hα
    subst m
    subst α
    exact Y.weakSecondFamily
  obtain ⟨W,hW⟩ := explicit_of_mapped F X.mesh X.stage X.approximation
    X.gradientConvergence X.H01Convergence
  have hmono := volumeVariation_monotone P.initial (m := 1) le_rfl P.regularCell
  have ht := X.interstageRates
  rw [X.modulus_eq_original] at ht
  exact ⟨F,X,W,⟨Y⟩,hw,T.uniformTransportBounds hk,T.initialModulusRates hk hmono (le_refl _),
    ht,fun β hβ => T.powers hk P.regularCell hs (hdiff β hβ),hpow X.mesh X.normalized,hW⟩

namespace SuppliedHolder

/-- The frozen maps retain the chosen Hölder exponent on each volume
cell. Neither the original interior maps nor their common restrictions
away from the boundary must have this exponent. -/
theorem small_preparation (hd : 2 ≤ d) (hm : 1 ≤ m)
    (P : CellwisePresentation Ω m) (ha : 0 < α) (ha' : α ≤ 1)
    (hf : P.HolderTraces α) (hne : (Ω : Set (E d)).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : FrozenStage P.initial m, B.L = 2 ∧
      (∀ x ∈ (Ω : Set (E d)), dist (B.step.forward x) x < ε) ∧
      (∀ x ∈ (Ω : Set (E d)), ∀ y ∈ (Ω : Set (E d)),
        dist (B.step.forward x-x) (B.step.forward y-y) ≤ ε*dist x y) ∧
      (∀ i, TopDerivativeHolder m α (B.base.mesh.T i).forward (B.base.mesh.T i).refCell) ∧
      ∀ i, TopDerivativeHolder m α (B.base.mesh.T i).inverse (B.base.mesh.T i).cell := by
  obtain ⟨G,C,_,_,h⟩ := strongInstabilitySuppliedHolder hd hm P ha ha' hf 1 le_rfl
  obtain ⟨_,_,_,h'⟩ := h 1 zero_lt_one
  obtain ⟨_,X,_,⟨N⟩,_,hu,_⟩ := h' 1 2 zero_lt_one one_lt_two
  obtain ⟨J,⟨i,hi⟩,hv,hl⟩ := X.small_stage hne hε
  obtain ⟨K⟩ := reservoir_of_whole_cell (X.atStage J).toFixedRealization i hi
  obtain ⟨S⟩ := X.geometry.initialSubdivision J
  obtain ⟨hL,hI⟩ := hu.initial J
  refine ⟨⟨X.atStage J,K,X.initial J,S,2,hL,hI,X.geometry.initialDomain J,
    X.geometry.initialBoundary J,X.geometry.initialOutside J⟩,rfl,hv,hl,?_,?_⟩
  · intro i
    exact ⟨_,mul_nonneg (G.forward_pos _).le (Real.rpow_nonneg Metric.diam_nonneg _),
      N.forwardHolder J i⟩
  · intro i
    exact ⟨_,mul_nonneg (G.inverse_pos _).le (Real.rpow_nonneg Metric.diam_nonneg _),
      N.inverseHolder J i⟩

end SuppliedHolder
end RitzPk
