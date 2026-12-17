import RitzPk.FitV8Catalogue
import RitzPk.RawSupplyOnReference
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

def Actual (F : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν)
    (G : P27CompletionConstants) (idx : ℕ → ℕ) : Prop :=
  ∃ R : ∀ j, OneHostReplacement (S.mesh (idx j)),
    (∀ j, (F.stage j).trial = (R j).mesh.pkStage k) ∧
    (∀ j p, ((S.mesh (idx j)).pkStage p).V ≤ ((R j).mesh.pkStage p).V) ∧
    (∀ j, (R j).mesh.PolynomialGeometryOn S.q) ∧
    (∀ j, (R j).mesh.MetricBounds G.normalized) ∧
    (∀ r : ℕ, 2 ≤ r → r ≤ S.q → ∀ j i x, x ∈ interior ((R j).mesh.T i).refCell →
      ‖iteratedFDeriv ℝ r ((R j).mesh.T i).forward x‖ ≤
        G.derivativeFactor * S.C r * diam ((R j).mesh.T i).cell ^ r) ∧
    let cell := fun j => ((S.mesh (idx j)).T (R j).host).cell
    Nonempty (SeparatedHosts O C.support cell) ∧
      ∀ j, tsupport (F.source j : E d → ℝ) ⊆ interior (cell j)

theorem actual_of_jets (idx : ℕ → ℕ) (R : ∀ j, OneHostReplacement (S.data.mesh (idx j)))
    (hF : ∀ j, F.stage j = .mapped (S.domain (idx j)) (R j).mesh)
    (hJ : ∀ j, Jets (R j).mesh S.data.q G.normalized (S.data.coefficients G))
    (hS : Nonempty (SeparatedHosts O C.support (fun j => ((S.data.mesh (idx j)).T (R j).host).cell)))
    (hU : ∀ j, tsupport (F.source j : E d → ℝ) ⊆
      interior (((S.data.mesh (idx j)).T (R j).host).cell)) : S.Actual F G idx := by
  refine ⟨fun j => S.original _ (R j),?_,fun j p => (S.original _ (R j)).fullSpace_le p,?_,
    fun j => (S.rep _).replacement_metric (R j) (hJ j).metric,?_,hS,hU⟩
  · intro j
    rw [hF]
    rfl
  · intro j i t
    obtain ⟨p,hp,he⟩ := (hJ j).polynomial i t
    refine ⟨p,hp,?_⟩
    intro x hx
    exact (congrArg (fun y : E d => y t) (S.original_forward _ (R j) i hx)).trans (he hx)
  · intro r hr hrq j i x hx
    rw [S.original_jet _ (R j) r i hx]
    exact (hJ j).higher r hr hrq i x hx

theorem catalogue_original {ε : ℝ} {U : CommonInput O ε}
    (X : PrescribedEntryExtras (S.data.entry (by omega)) U G k hd C Λ ν F) (hs : SeparatedAt X) :
    S.Actual F G (linearLevel ((S.data.plan (by omega)).shift + X.offset) X.slope) := by
  rw [translated_linear]
  obtain ⟨⟨H,_⟩,hu⟩ := hs
  exact S.actual_of_jets _ X.replace X.stage_eq (S.data.I06_jets X) ⟨H⟩ hu

end RitzPk.RawSupply.OnReference
