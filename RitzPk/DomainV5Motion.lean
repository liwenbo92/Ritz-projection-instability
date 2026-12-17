import RitzPk.DomainV5Supply
import RitzPk.Completion.Public.IntrinsicRateClass

noncomputable section
set_option autoImplicit false
namespace RitzPk.DomainV5
open RitzMain.Analysis.Sobolev Completion Completion.Public
open Completion.Public.PolynomialHistory Set Filter
open scoped Topology

variable {n q : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

def JointEnergy {d k : ℕ} {D B : TopologicalSpace.Opens (E d)}
    {hd : 2 ≤ d} {ell Λ ν : ℝ} {C : StructuralConstants d B}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras D B q k hd C ell Λ ν F) : Prop :=
  ∀ u : H01 D,
    Tendsto (fun j => ‖X.fixedInput u -
      (F.stage j).ambientOperator B (F.inner j) hd (X.fixedInput u)‖) atTop (𝓝 0) ∧
    Tendsto (fun j => ‖H01_inclusion (F.inner j) (X.computedTransported u j) -
      X.fixedInput u‖) atTop (𝓝 0) ∧
    Tendsto (fun j => ‖X.pulledBack u j - u‖) atTop (𝓝 0) ∧
    ∀ j (v : (F.stage j).trial.V),
      H01_dirichlet (F.stage j).trial.D (X.computedTransported u j) v =
      H01_dirichlet (F.stage j).trial.D ((X.transport j).map u) v

theorem jointEnergy {d k : ℕ} {D B : TopologicalSpace.Opens (E d)}
    {hd : 2 ≤ d} {ell Λ ν : ℝ} {C : StructuralConstants d B}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras D B q k hd C ell Λ ν F)
    (hb : Bornology.IsBounded (B : Set (E d))) : JointEnergy X := by
  intro u
  refine ⟨X.fixed_H01_convergence hb u, ?_, X.pulledBack_convergence hb u,
    X.computedTransported_variational u⟩
  simpa only [X.projectedTransported_eq_extension] using
    X.projectedTransported_H01_convergence hb u

def UniformMotion (hd : 2 ≤ n+1) (P : BoundaryPresentation Ω q) : Prop :=
  ∃ (Y : ProjectedCatalogue hd P) (L : UniversalReferenceClock Y.T.realization q)
      (B : TopologicalSpace.Opens (E (n+1))),
    Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    IsCompact Y.I.support ∧ Y.I.support ⊆ (Ω : Set (E (n+1))) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
      (H : PersistentHistoryConstants (n+1) k), C.support = Y.I.support ∧
      ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν →
        ∃ (F : StrongFamily B k hd .nonnegative C ell Λ ν)
          (X : Reading Y.T.realization ∅ q G H F),
          Nonempty (PersistentUniversalClock X.persistent (X.original.symm ▸ L)) ∧
          (∀ j, Y.I.support ⊆ ((F.stage j).trial.D : Set (E (n+1)))) ∧ JointEnergy X.motion

theorem uniformMotion (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (hP : P.RateClassR)
    (hne : (Ω : Set (E (n+1))).Nonempty) : UniformMotion hd P := by
  obtain ⟨J,hempty⟩ := hP.2
  obtain ⟨B,hB,hb,hbuf⟩ := NodalImage.buffer_exists P.realization.mesh.bounded
  obtain ⟨Y⟩ := projected_catalogue hd hq P hne
  obtain ⟨L⟩ := universalPolynomialClock_exists q hq _ (Y.subpower hP.1) 1 zero_lt_one
  let K : UniversalReferenceClock Y.T.realization q :=
    ⟨1,zero_lt_one,Y.regular,Y.subpower hP.1,L⟩
  refine ⟨Y,K,B,hB,hb,Y.I.support_compact,Y.I.support_inside,?_⟩
  intro k hk
  have hs := retain_supply hd hq J Y hB hb hbuf hk
  rw [single_dilation, hempty] at hs
  obtain ⟨Z,hZ⟩ := hs
  refine ⟨Z.C,Z.G,Z.H,hZ,?_⟩
  intro ell Λ ν hell hΛ hν
  obtain ⟨F,X,hX⟩ := Z.universal K rfl hell hΛ hν
  exact ⟨F,X,hX,fun j => hZ ▸ F.supportInside j,jointEnergy X.motion hb⟩

theorem boundaryInterpolation (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1)))) (hne : (Ω : Set (E (n+1))).Nonempty)
    (hreg : HasIntrinsicBelowOneBoundary Ω q) :
    ∃ P : BoundaryPresentation Ω q, P.RateClassR ∧ UniformMotion hd P := by
  obtain ⟨P,hP⟩ := intrinsic_presentation hd q hq Ω hΩ hne hreg
  exact ⟨P,hP,uniformMotion hd hq P hP hne⟩

end RitzPk.DomainV5
