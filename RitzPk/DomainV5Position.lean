import RitzPk.DomainV5Inner
noncomputable section
set_option autoImplicit false
namespace RitzPk.DomainV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric
open Completion Completion.Public Completion.Geometry
open scoped Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem inner_lipschitz (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    ∃ P : FixedFlowHeight Ω, ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
        (fun C Λ ν F => ∃ X : FaithfulInnerExtras P heightScale B k hd C ell Λ ν F,
          StrictMono X.level ∧ OwnScale X (fun t => B.rate/B.a*t)) := by
  obtain ⟨P,hp⟩ := G14_lipschitz hd hΩ hne hLip
  refine ⟨P,?_⟩
  intro k hk ell he
  obtain ⟨B,C,h⟩ := hp k hk ell he
  refine ⟨B,C,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,hX⟩ := h Λ ν hΛ hν
  exact ⟨F,X,hX,own_linear hΩ X hX⟩

theorem inner_holder (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (hreg : HasIntrinsicHolderBoundary Ω 1 α) :
    ∃ P : FixedFlowHeight Ω, ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
        (fun C Λ ν F => ∃ X : FaithfulInnerExtras P
          (fun m => (heightScale m)^(1+α)) B k hd C ell Λ ν F,
            StrictMono X.level ∧ OwnScale X (fun t => B.rate/B.a^(1+α)*t^(1+α))) := by
  obtain ⟨P,hp⟩ := G14_holder hd hΩ hne α hα hα1 hreg
  refine ⟨P,?_⟩
  intro k hk ell he
  obtain ⟨B,C,h⟩ := hp k hk ell he
  refine ⟨B,C,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,hX⟩ := h Λ ν hΛ hν
  exact ⟨F,X,hX,own_holder hΩ hα X hX⟩

theorem inner_C1 (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 1) :
    ∃ P : FixedFlowHeight Ω, ∃ ω : ℝ → ℝ,
      Monotone ω ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ (∀ t : ℝ, 0 < t → t ≤ ω t) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
          (fun C Λ ν F => ∃ X : FaithfulInnerExtras P
            (fun m => heightScale m*ω (heightScale m)) B k hd C ell Λ ν F,
              StrictMono X.level ∧ OwnScale X (fun t => B.rate * (t/B.a) * ω (t/B.a))) := by
  obtain ⟨P,ω,hw,h0,hl,hp⟩ := G14_C1 hd hΩ hne hreg
  refine ⟨P,ω,hw,h0,hl,?_⟩
  intro k hk ell he
  obtain ⟨B,C,h⟩ := hp k hk ell he
  refine ⟨B,C,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,hX⟩ := h Λ ν hΛ hν
  exact ⟨F,X,hX,own_C1 hΩ hw hl X hX⟩

end RitzPk.DomainV5
