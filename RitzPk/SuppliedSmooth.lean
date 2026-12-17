import RitzPk.SmoothTraces
import RitzPk.SmoothMovingStages
import RitzPk.SuppliedHolder

/-!
# Direct smooth output on a supplied C¹ volume complex

One sequence handles all finite orders. Smoothness of each transported
parametrization is piecewise in the original reference coordinates. It
does not imply that the ambient change of variables has a smooth old
inverse when the supplied volume map is only C¹.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set Filter Completion Completion.Public
open scoped Topology Distributions NNReal
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure SmoothOnStages {R : FixedRealization Ω} {k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
    (X : RegularTransportExtras R 1 k hd C ell Λ ν F) (G : RegularGeometryConstants) where
  smooth : ∀ j i, SmoothCellGeometry ((X.mesh j).T i)
  normalizedEveryOrder : ∀ m : ℕ, NormalizedRegularMaps X.mesh m G
  initialParametrization : ∀ j i, Nonempty (PiecewiseSmoothOn
    ((X.initial j).forward ∘ (R.mesh.T i).forward) (R.mesh.T i).refCell)
  interstageParametrization : ∀ i j (h : i ≤ j) a, Nonempty (PiecewiseSmoothOn
    ((X.interstage i j h).forward ∘ ((X.mesh i).T a).forward) ((X.mesh i).T a).refCell)

def SmoothOnStages.ofGeometry {R : FixedRealization Ω} {k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} {G : RegularGeometryConstants}
    (X : DirectRegularFullExtras R 1 k hd C ell Λ ν F G)
    (Y : ∀ j i, SmoothCellGeometry ((X.mesh j).T i))
    (Z : ∀ m : ℕ, NormalizedRegularMaps X.mesh m G) :
    SmoothOnStages X.toRegularTransportExtras G where
  smooth := Y
  normalizedEveryOrder := Z
  initialParametrization := by
    intro j i
    obtain ⟨T⟩ := X.geometry.initialSubdivision j
    obtain ⟨_,_,hl⟩ := X.geometry.initialBiLipschitz j
    exact T.smoothPieces (R := R) (X.initial j).inverse_forward hl (Y j) i
  interstageParametrization := by
    intro i j h a
    obtain ⟨T⟩ := X.geometry.interstageSubdivision i j h
    obtain ⟨_,_,hl⟩ := X.geometry.interstageBiLipschitz i j h
    exact T.smoothPieces (R := (X.atStage i).toFixedRealization)
      (X.interstage i j h).inverse_forward hl (Y j) a

namespace SuppliedSmooth

theorem direct_local (hd : 2 ≤ d) (R : FixedRealization Ω) (ht : SmoothTraces R)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) 1) (hk : 1 ≤ k) :
    ∃ a b : ℝ, 0 < b ∧ ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω),
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        ∃ X : LocalReconstruction R 1 F G a b,
          (∀ j, (X.mesh j).maxDiameter ≤ 1) ∧
          (∀ j i, Nonempty (SmoothCellGeometry ((X.mesh j).T i))) ∧
          (∀ m, Nonempty (NormalizedRegularMaps X.mesh m G)) := by
  obtain ⟨P,rfl,hg⟩ := ht.closedFaces
  exact RegularPhysical.Moving.Smooth.smooth_direct_local hd hg reg hk

end SuppliedSmooth

theorem strongInstabilitySuppliedSmooth (hd : 2 ≤ d)
    (P : CellwisePresentation Ω 1) (ht : SmoothTraces P.initial)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω) (D : ℝ → ℝ),
    (∀ β, 0 < D β) ∧ ∀ ell : ℝ, 0 < ell →
    ∃ A B : ℕ → ℝ, (∀ r, 0 < A r ∧ 0 < B r) ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
      (X : DirectRegularFullExtras P.initial 1 k hd C ell Λ ν F G)
      (W : ℕ → TestFunction Ω ℝ ⊤),
      Nonempty (SmoothOnStages X.toRegularTransportExtras G) ∧
      UniformTransportBounds X.toRegularTransportExtras ∧
      InitialModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      InterstageModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      (∀ β, VolumeExponent P.initial β →
        InitialPowerRates X.toRegularTransportExtras β (D β) ∧
        InterstagePowerRates X.toRegularTransportExtras β (D β)) ∧
      (∀ m, ChartPowers X.mesh m ell A B) ∧ MappedSequence F X.mesh W := by
  obtain ⟨a,b,hb,G,C,h⟩ := SuppliedSmooth.direct_local hd P.initial ht P.regularCell hk
  obtain ⟨L,hL,huse⟩ := LocalReconstruction.layers hd P.initial C hb
  let G' := G.setLayer L hL
  obtain ⟨D,hD,hdiff⟩ := volumeExponentBudget P.initial G'
  refine ⟨G',C,D,hD,?_⟩
  intro ell hell
  obtain ⟨A,B,hAB,hpow⟩ := sharpChartPowers (by omega : 0 < d) G' ell hell
  refine ⟨A,B,hAB,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,Q,hs,hsm,hN⟩ := h ell hell Λ ν hΛ hν
  obtain ⟨V,hV⟩ := huse Q
  let T := Q.complete hL V hV
  let X := T.direct le_rfl hk P.regularCell
  let N (m : ℕ) := Classical.choice (hN m)
  let Y := SmoothOnStages.ofGeometry X (fun j i => Classical.choice (hsm j i))
    (fun m => ⟨(N m).forwardRegular,(N m).inverseRegular,(N m).metric,
      (N m).jacobian,(N m).forwardBound,(N m).inverseBound⟩)
  obtain ⟨W,hW⟩ := explicit_of_mapped F X.mesh X.stage X.approximation
    X.gradientConvergence X.H01Convergence
  have hmono := volumeVariation_monotone P.initial (m := 1) le_rfl P.regularCell
  have hbetween := X.interstageRates
  rw [X.modulus_eq_original] at hbetween
  exact ⟨F,X,W,⟨Y⟩,T.uniformTransportBounds hk,T.initialModulusRates hk hmono (le_refl _),
    hbetween,fun β hβ => T.powers hk P.regularCell hs (hdiff β hβ),
    fun m => hpow X.mesh (Y.normalizedEveryOrder m),hW⟩

namespace SuppliedSmooth

theorem small_preparation (hd : 2 ≤ d) (P : CellwisePresentation Ω 1)
    (ht : SmoothTraces P.initial) (hne : (Ω : Set (E d)).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : FrozenStage P.initial 1, B.L = 2 ∧
      (∀ x ∈ (Ω : Set (E d)), dist (B.step.forward x) x < ε) ∧
      (∀ x ∈ (Ω : Set (E d)), ∀ y ∈ (Ω : Set (E d)),
        dist (B.step.forward x-x) (B.step.forward y-y) ≤ ε*dist x y) ∧
      (∀ i, Nonempty (SmoothCellGeometry (B.base.mesh.T i))) := by
  obtain ⟨G,C,_,_,h⟩ := strongInstabilitySuppliedSmooth hd P ht 1 le_rfl
  obtain ⟨_,_,_,h'⟩ := h 1 zero_lt_one
  obtain ⟨_,X,_,⟨N⟩,hu,_⟩ := h' 1 2 zero_lt_one one_lt_two
  obtain ⟨J,⟨i,hi⟩,hv,hl⟩ := X.small_stage hne hε
  obtain ⟨K⟩ := reservoir_of_whole_cell (X.atStage J).toFixedRealization i hi
  obtain ⟨S⟩ := X.geometry.initialSubdivision J
  obtain ⟨hL,hI⟩ := hu.initial J
  exact ⟨⟨X.atStage J,K,X.initial J,S,2,hL,hI,X.geometry.initialDomain J,
    X.geometry.initialBoundary J,X.geometry.initialOutside J⟩,rfl,hv,hl,fun a => ⟨N.smooth J a⟩⟩

end SuppliedSmooth
end RitzPk
