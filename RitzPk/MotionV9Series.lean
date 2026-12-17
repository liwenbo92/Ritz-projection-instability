import RitzPk.MovingFixed
noncomputable section
set_option autoImplicit false
namespace RitzPk.MotionV09
open RitzMain.Analysis.Sobolev Set Filter Completion Completion.Public Completion.Inputs
open scoped Topology Distributions NNReal
variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {α : ℝ}
  {hd : 2 ≤ d} {C : StructuralConstants d Ω} {M : ℕ → MappedMesh Ω}
  {ell Λ ν : ℝ} {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}

def A (V : MovingPlacement k C hd M) := (2:ℝ)^V.slope / V.catalogue.ratio
def gain (V : MovingPlacement k C hd M) := V.catalogue.signal / V.catalogue.reaction

structure Same (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    (V : MovingPlacement k C hd M) : Prop where
  stage : ∀ j, F.stage j = .mapped Ω (M j)
  source : ∀ j x, F.source j x = V.packet.family.source j x
  clock : ∀ j : ℕ, V.offset + V.slope*j = (V.offset-V.slope) + V.slope*(j+1)
  base : 1 < A V
  threshold : 0 < Real.log C.growth / Real.log (A V) ∧ Real.log C.growth / Real.log (A V) < 1/2
  holder : ∀ α : ℝ, 0 < α → α < Real.log C.growth / Real.log (A V) →
    ∃ U : GluedInputResult V.packet.family (holderCoefficient (A V) α) hd,
      FamilySeries V.packet.family (holderCoefficient (A V) α) U.u U.value ∧
      Continuous U.value ∧ HolderBound U.value α ∧ 1 < C.growth * (A V)^(-α) ∧
      ‖H01_gradient Ω U.u‖ ≤ (2*C.sourceEnergy) / Real.sqrt 3 ∧
      ∀ j : ℕ, gain V * (A V)^α * (C.growth * (A V)^(-α))^(j+1) ≤
        (physicalEssentialSup Ω (mappedRitz hd k (M j) U.u)).toReal
  half : ∃ U : GluedInputResult V.packet.family (fun j : ℕ => C.growth ^ (-(j:ℝ)/2)) hd,
    FamilySeries V.packet.family (fun j : ℕ => C.growth ^ (-(j:ℝ)/2)) U.u U.value ∧
    Continuous U.value ∧ HolderBound U.value (halfExponent C.growth (A V)) ∧
    ‖H01_gradient Ω U.u‖ ≤ (2*C.sourceEnergy) / Real.sqrt 3 ∧
    ∀ j : ℕ, gain V * C.growth ^ (((j:ℝ)+2)/2) ≤
      (physicalEssentialSup Ω (mappedRitz hd k (M j) U.u)).toReal

theorem same (V : MovingPlacement k C hd M)
    (hst : ∀ j, F.stage j = .mapped Ω (M j))
    (h : MappedSequence F M (fun j => (V.packet.cert j).input)) : Same F V := by
  have hr := V.rates
  refine ⟨hst,?_,V.level,hr.base,?_,?_,?_⟩
  · intro j x
    exact congrFun (h.sameSource j).symm x
  · rw [V.gain]
    exact hr.threshold
  · rw [V.gain]
    intro α ha ha'
    obtain ⟨U,hU,hc,hb,hg,_,ho⟩ := hr.holder α ha ha'
    exact ⟨U,hU,hc,hb,hg,U.normEnergy,fun j => (ho j).trans_eq (V.actual U.u j)⟩
  · rw [V.gain]
    obtain ⟨U,hU,hc,hb,_,ho⟩ := hr.halfHolder
    exact ⟨U,hU,hc,hb,U.normEnergy,fun j => (ho j).trans_eq (V.actual U.u j)⟩

end RitzPk.MotionV09
