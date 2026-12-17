import RitzPk.Completion.Public.FlowWithHierarchy
import RitzPk.Completion.Public.FlowHeightHolder
import RitzPk.Completion.Public.FlowHeightC1
import RitzPk.Completion.Public.StaircaseFitting

import RitzPk.Completion.Public.FaithfulPrismRoutes

/-!
# Faithful inner domains from actual one-sided boundary hypotheses
The intrinsic cases use a hierarchy constructed for the chosen level.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric MeasureTheory
open RitzPk.Completion.Geometry
open scoped Topology ENNReal Classical

variable {d : ℕ} {Ω D : TopologicalSpace.Opens (E d)}

theorem faithful_flow_representation (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    Nonempty (FixedFlowHeight Ω) := by
  exact fixed_flow_of_lipschitz (by omega) hΩ hne hLip

/-! ## G15 surplus producer and transfer to the G14 clocks -/

theorem G15_surplus_tail (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
        (fun C Λ ν F => ∃ X : FaithfulInnerExtras P
          (fun m => Q.surplusTail P.height m+(heightScale m)^2) B k hd C ell Λ ν F,
            StrictMono X.level ∧ ∀ J p, p ∈ frontier (P.proxy : Set (E d)) →
              X.height J p = Q.nodal (X.level J) P.height p -
                2*Q.surplusTail P.height (X.level J)-A₀*(heightScale (X.level J))^2) := by
  obtain ⟨B,hB⟩ := P.fitted_prisms hd Q
  exact G15_surplus_tail_of_fitted_prisms hd P Q B hB

/-- Forget the explicit shift formula after constructing the surplus family. -/
theorem surplus_families (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) : SurplusFamilies hd P Q := by
  obtain ⟨_,_,hfamily⟩ := G15_surplus_tail hd P Q
  intro k hk ell hell
  obtain ⟨B,C,hold⟩ := hfamily k hk ell hell
  refine ⟨B,C,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,hX,_⟩ := hold Λ ν hΛ hν
  exact ⟨F,X,hX⟩

theorem G14_lipschitz (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    ∃ P : FixedFlowHeight Ω, ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
        (fun C Λ ν F => ∃ X : FaithfulInnerExtras P heightScale B k hd C ell Λ ν F,
          StrictMono X.level) := by
  obtain ⟨P,⟨Q⟩⟩ := flow_with_hierarchy hd hΩ hne hLip
  exact ⟨P, fun k hk ell hell =>
    faithful_linear_rate hd P Q (surplus_families hd P Q) k hk ell hell⟩

theorem G14_C1_height (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) (hreg : MacroHeightC1 P Q) :
    ∃ ω : ℝ → ℝ, Monotone ω ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ ω t) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
          (fun C Λ ν F => ∃ X : FaithfulInnerExtras P
            (fun m => heightScale m*ω (heightScale m)) B k hd C ell Λ ν F,
              StrictMono X.level) :=
  G14_C1_height_of_surplus hd P Q (surplus_families hd P Q) hreg

theorem G14_holder_height (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hreg : MacroHeightHolder P Q α) :
    ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
        (fun C Λ ν F => ∃ X : FaithfulInnerExtras P
          (fun m => (heightScale m)^(1+α)) B k hd C ell Λ ν F,
            StrictMono X.level) :=
  G14_holder_height_of_surplus hd P Q α hα hα1 (surplus_families hd P Q) hreg

theorem intrinsic_C1_flow_presentation (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 1) :
    ∃ P : FixedFlowHeight Ω, ∃ Q : SurfaceP1Hierarchy P.proxy, MacroHeightC1 P Q := by
  obtain ⟨P,⟨Q⟩⟩ := flow_with_hierarchy hd hΩ hne (oneSided_lipschitz_of_C1 hreg)
  exact ⟨P,Q,P.macro_C1_of_regular Q hreg⟩

theorem G14_C1 (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 1) :
    ∃ P : FixedFlowHeight Ω, ∃ ω : ℝ → ℝ,
      Monotone ω ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ (∀ t : ℝ, 0 < t → t ≤ ω t) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
          (fun C Λ ν F => ∃ X : FaithfulInnerExtras P
            (fun m => heightScale m*ω (heightScale m)) B k hd C ell Λ ν F,
              StrictMono X.level) := by
  obtain ⟨P,Q,hQ⟩ := intrinsic_C1_flow_presentation hd hΩ hne hreg
  obtain ⟨ω,hωm,hω0,hωlow,hfamily⟩ := G14_C1_height hd P Q hQ
  exact ⟨P,ω,hωm,hω0,hωlow,hfamily⟩

theorem intrinsic_holder_flow_presentation (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hreg : HasIntrinsicHolderBoundary Ω 1 α) :
    ∃ P : FixedFlowHeight Ω, ∃ Q : SurfaceP1Hierarchy P.proxy, MacroHeightHolder P Q α := by
  have hC : HasOneSidedRegularBoundary (Ω : Set (E d)) 1 := by
    intro z hz
    obtain ⟨G,hG,_⟩ := hreg z hz
    exact ⟨G,hG⟩
  obtain ⟨P,⟨Q⟩⟩ := flow_with_hierarchy hd hΩ hne (oneSided_lipschitz_of_C1 hC)
  exact ⟨P,Q,P.macro_holder_of_regular Q hα hα1 hreg⟩

theorem G14_holder (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hreg : HasIntrinsicHolderBoundary Ω 1 α) :
    ∃ P : FixedFlowHeight Ω, ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
        (fun C Λ ν F => ∃ X : FaithfulInnerExtras P
          (fun m => (heightScale m)^(1+α)) B k hd C ell Λ ν F,
            StrictMono X.level) := by
  obtain ⟨P,Q,hQ⟩ := intrinsic_holder_flow_presentation hd hΩ hne α hα hα1 hreg
  exact ⟨P,G14_holder_height hd P Q α hα hα1 hQ⟩

end RitzPk.Completion.Public
