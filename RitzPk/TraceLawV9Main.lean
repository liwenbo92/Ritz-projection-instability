import RitzPk.TraceLawV9Cells
noncomputable section
set_option autoImplicit false
namespace RitzPk.RawSupply.OnReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Set Filter Metric MeasureTheory
open scoped Topology Distributions ENNReal

variable {d k : ℕ} {O : TopologicalSpace.Opens (E d)} (S : OnReference O)
  {hd : 2 ≤ d} {C : StructuralConstants d S.ambient} {Λ ν : ℝ}
  {F : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν}
  {G : P27CompletionConstants}

open Completion.Public.PolynomialHistory.V09

def ActualBoundary (F : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν)
    (G : P27CompletionConstants) (idx : ℕ → ℕ) : Prop :=
  ∃ R : ∀ j, OneHostReplacement (S.mesh (idx j)),
    (∀ j, (F.stage j).trial = (R j).mesh.pkStage k) ∧
    (∀ j p, ((S.mesh (idx j)).pkStage p).V ≤ ((R j).mesh.pkStage p).V) ∧
    (∀ j, (R j).mesh.PolynomialGeometryOn S.q) ∧
    (∀ j, (R j).mesh.MetricBounds G.normalized) ∧
    (∀ r : ℕ, 2 ≤ r → r ≤ S.q → ∀ j i x, x ∈ interior ((R j).mesh.T i).refCell →
      ‖iteratedFDeriv ℝ r ((R j).mesh.T i).forward x‖ ≤
        G.derivativeFactor * S.C r * diam ((R j).mesh.T i).cell ^ r) ∧
    (∀ j, Inheritance (R j)) ∧
    let cell := fun j => ((S.mesh (idx j)).T (R j).host).cell
    Nonempty (SeparatedHosts O C.support cell) ∧
      ∀ j, tsupport (F.source j : E d → ℝ) ⊆ interior (cell j)

theorem Actual.with_boundary {idx : ℕ → ℕ} (h : S.Actual F G idx) :
    S.ActualBoundary F G idx := by
  obtain ⟨R,ht,hv,hp,hm,hj,⟨sep⟩,hs⟩ := h
  refine ⟨R,ht,hv,hp,hm,hj,?_,⟨sep⟩,hs⟩
  intro j
  apply boundary_law
  have hi := F.supportInside j
  rw [ht] at hi
  exact (sep.inside j).trans hi

end RitzPk.RawSupply.OnReference
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.RawSupply.Background
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Set Filter Metric MeasureTheory
open scoped Topology Distributions ENNReal
open Completion.Public.SuppliedLocalized

variable {d : ℕ} {O : TopologicalSpace.Opens (E d)}

theorem family_boundary (B : Background O) (hd : 2 ≤ d) (hne : (O : Set (E d)).Nonempty) :
    let S := B.supply hd
    ∃ H : HostSelection O (S.data.family (by omega)), ∀ k, 1 ≤ k →
      ∃ C : StructuralConstants d S.ambient, C.support = H.compact ∧
      ∃ G : P27CompletionConstants, ∃ A : SuppliedNormalized.InsertionConstants,
        ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ Y : Finished S.data hd H k C G A Λ ν, Localized Y ∧
          DomainV5.BothInputs S.originalInside Y.family ∧
          S.ActualBoundary Y.family G (linearLevel ((S.data.plan (by omega)).shift + Y.offset) Y.slope) :=
by
  intro S
  obtain ⟨H,hH⟩ := one_family B hd hne
  refine ⟨H,?_⟩
  intro k hk
  obtain ⟨C,hC,G,A,h⟩ := hH k hk
  refine ⟨C,hC,G,A,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨Y,hl,hb,ha⟩ := h Λ ν hΛ hν
  exact ⟨Y,hl,hb,OnReference.Actual.with_boundary S ha⟩

theorem countable_boundary (hd3 : 3 ≤ d) (hne : (O : Set (E d)).Nonempty)
    (collection : ℕ → Background O) (ε : ℝ) (hε : 0 < ε) :
    let hd : 2 ≤ d := by omega
    ∃ U : CommonInput O ε, ‖H01_gradient O U.u‖ < ε ∧ (∀ x, U.value x ≤ 1) ∧
      ∀ a k : ℕ, 1 ≤ k → let S := (collection a).supply hd
      ∃ C : StructuralConstants d S.ambient, tsupport U.value ⊆ C.support ∧
        C.support ⊆ (O : Set (E d)) ∧
        ∃ G : P27CompletionConstants, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ (F : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν)
          (X : PrescribedEntryExtras (S.data.entry (by omega)) U G k hd C Λ ν F),
          FixedInputGrowth F (H01_inclusion S.originalInside U.u) ∧
          DomainV5.BothInputs S.originalInside F ∧ SeparatedAt X ∧
          S.ActualBoundary F G (linearLevel ((S.data.plan (by omega)).shift + X.offset) X.slope) :=
by
  intro hd
  obtain ⟨U,hu,hv,h⟩ := countable hd3 hne collection ε hε
  refine ⟨U,hu,hv,?_⟩
  intro a k hk S
  obtain ⟨C,hC,hi,G,hG⟩ := h a k hk
  refine ⟨C,hC,hi,G,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,hg,hb,hs,ha⟩ := hG Λ ν hΛ hν
  exact ⟨F,X,hg,hb,hs,OnReference.Actual.with_boundary S ha⟩

end RitzPk.RawSupply.Background

end
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.V09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry Set MeasureTheory Filter Metric
open NodalImage RawSupply
open scoped Classical ENNReal Distributions Topology NNReal
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {hd : 2 ≤ n+1} {P : BoundaryPresentation Ω q} {J : P.MixedJoins q}
  {ω : ℝ → ℝ}

/-- The background sequence consists of actual polynomial meshes, selected
before both the solution degree and the grading. The mesh index includes
the fixed shift from the initial normalization of the physical supply. -/
theorem boundary_preselection (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (hΩ : Bornology.IsBounded (Ω : Set (E (n+1)))) (hne : (Ω : Set (E (n+1))).Nonempty)
    (hreg : HasIntrinsicBelowOneBoundary Ω q) :
    ∃ B : TopologicalSpace.Opens (E (n+1)), Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∃ X : Row Ω B q, ∃ (hΩ : Ω ≤ B) (K : Set (E (n+1))), IsCompact K ∧ K ⊆ (Ω : Set (E (n+1))) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ C : StructuralConstants (n+1) B, C.support = K ∧
        ∃ A : RegularGeometryConstants, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily B k hd .nonnegative C 1 Λ ν, ∃ Y : X.Result hΩ A F,
          ∀ j, Inheritance (Y.replace j) := by
  obtain ⟨B,hb,X,hΩ',K,hK,hi,h⟩ := theorem_9_1 hd hq hΩ hne hreg
  refine ⟨B,hb,X,hΩ',K,hK,hi,?_⟩
  intro k hk
  obtain ⟨C,hC,A,hA⟩ := h k hk
  refine ⟨C,hC,A,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,⟨Y⟩⟩ := hA Λ ν hΛ hν
  refine ⟨F,Y,?_⟩
  intro j
  apply boundary_law
  have hi' := F.supportInside j
  rw [Y.physical] at hi'
  exact (Y.separated.inside j).trans hi'
end RitzPk.Completion.Public.PolynomialHistory.V09
end
