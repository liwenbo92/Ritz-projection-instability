import RitzPk.FitV8CellRows
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric
open RitzPk.Completion.Inputs
open scoped Topology Distributions ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open SuppliedLocalized

def SeparatedAt {E₀ : P27FamilyEntry Ω} {ε : ℝ} {U : CommonInput Ω ε}
    {G : P27CompletionConstants} {k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d E₀.ambient}
    {Λ ν : ℝ} {F : StrongFamily E₀.ambient k hd .nonnegative C E₀.ell Λ ν}
    (X : PrescribedEntryExtras E₀ U G k hd C Λ ν F) : Prop :=
  let S := fun j => ((E₀.family.mesh (linearLevel X.offset X.slope j)).T (X.replace j).host).cell
  (∃ H : SeparatedHosts Ω C.support S, H.limitPoint = U.accumulation) ∧
    ∀ j, tsupport (F.source j : E d → ℝ) ⊆ interior (S j)

namespace SuppliedLocalized.BandBanks
open RitzMain.Analysis.ScaleSelection AvailableScales
open scoped Classical

variable {hd : 2 ≤ d} (A : BandBanks Ω hd)

theorem located {s : ℕ} {L factor : ℝ} {ε : ℝ} (hε : 0 < ε) (t N : ℕ)
    (Y : ∀ j, A.Entry s L factor (A.indexOnRow ε hε s t (2*j+N)) (2*j+N+1)) :
    let S := fun j => (((A.B (Nat.unpair s).2).mesh
      (A.indexOnRow ε hε s t (2*j+N))).T (Y j).replacement.host).cell
    ∃ H : SeparatedHosts Ω A.G.common S, H.limitPoint = A.G.center := by
  let H := A.H (Nat.unpair s).2
  let l := fun j => siblingLevel (A.physicalRow ε hε s t) (2*j+N)
  have hi : Function.Injective l := by
    intro i j he
    have e : (A.physicalRow ε hε s t,2*i+N) = (A.physicalRow ε hε s t,2*j+N) :=
      siblingLevel_pair_injective he
    have h := congrArg Prod.snd e
    dsimp at h
    omega
  have hc : (fun j => (((A.B (Nat.unpair s).2).mesh
      (A.indexOnRow ε hε s t (2*j+N))).T (Y j).replacement.host).cell) =
      (fun j => H.cell (l j)) := by
    funext j
    rw [(Y j).host_eq]
    rfl
  dsimp only
  rw [hc]
  refine ⟨⟨fun j => ((A.B (Nat.unpair s).2).mesh (H.shift+l j)).T
    (H.host (H.shift+l j)) |>.compactCell,fun j => H.cell_common (l j),
    fun _ _ h => H.cell_disjoint H (hi.ne h),A.G.center,
    A.G.inside (mem_closedBall_self A.G.positive.le),?_,?_⟩,rfl⟩
  · intro j h
    have hh := (H.cell_band _ h).1
    rw [dist_self] at hh
    linarith [A.G.scale_pos (l j)]
  · intro x hx
    obtain ⟨V,hV,hxV,hf⟩ := A.G.locallyFiniteOff l hi x hx
    refine ⟨V,hV,hxV,hf.subset ?_⟩
    rintro i ⟨y,hy,hiy⟩
    exact ⟨y,hy,H.cell_band _ hiy⟩

theorem separated_linear {E : P27FamilyEntry Ω} {ε : ℝ} {U : CommonInput Ω ε}
    {G : P27CompletionConstants} {k : ℕ} {C : StructuralConstants d E.ambient}
    {Λ ν : ℝ} {F : StrongFamily E.ambient k hd .nonnegative C E.ell Λ ν}
    (index : ℕ → ℕ) (linear : ∃ b l, 1 ≤ l ∧ index = linearLevel b l)
    (R : ∀ J, OneHostReplacement (E.family.mesh (index J)))
    (stage : ∀ J, F.stage J = .mapped (E.family.domain (index J)) (R J).mesh)
    (metric : ∀ J, (R J).mesh.MetricBounds G.normalized)
    (second : ∀ J i x, x ∈ ((R J).mesh.T i).refCell →
      ‖iteratedFDeriv ℝ 2 ((R J).mesh.T i).forward x‖ ≤
        G.derivativeFactor*E.control.secondConstant*(diam ((R J).mesh.T i).cell)^2)
    (higher : ∀ j : ℕ, 2 ≤ j → j ≤ E.geometryDegree → ∀ J i x,
      x ∈ ((R J).mesh.T i).refCell →
      ‖iteratedFDeriv ℝ j ((R J).mesh.T i).forward x‖ ≤
        G.derivativeFactor*E.control.forwardConstant j*(diam ((R J).mesh.T i).cell)^j)
    (approx : P27OriginalApproximation E F)
    (input : ∀ J, ∃ v : H01 (F.stage J).trial.D, H01_inclusion (F.inner J) v =
      H01_inclusion E.control.originalInside U.u) :
    let S := fun j => ((E.family.mesh (index j)).T (R j).host).cell
    (∃ H : SeparatedHosts Ω C.support S, H.limitPoint = U.accumulation) →
    (∀ j, tsupport (F.source j : RitzMain.Analysis.Sobolev.E d → ℝ) ⊆ interior (S j)) →
    ∃ X : PrescribedEntryExtras E U G k hd C Λ ν F, SeparatedAt X := by
  obtain ⟨b,l,hl,rfl⟩ := linear
  choose v hv using input
  exact fun hs ht => ⟨⟨b,l,hl,R,stage,metric,second,higher,approx,v,hv⟩,hs,ht⟩

end SuppliedLocalized.BandBanks
end RitzPk.Completion.Public
