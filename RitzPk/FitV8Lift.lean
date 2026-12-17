import RitzPk.DomainV5Motion
import RitzPk.Completion.Public.QualitativeR64Assembly
import RitzPk.Completion.Public.QualitativeR64Proxy
import RitzPk.Completion.Public.QualitativeR64Family

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8
open RitzMain.Analysis.Sobolev Completion Completion.Public Set Filter
open scoped Topology
variable {d k q : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
    {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)

def lifted (j : ℕ) : Submodule ℝ (H01 Ω) :=
  ((X.mesh j).pkStage k).V.map (X.backTransport j).toLinearMap

private theorem sameTrial {T U : TrialStage d} (h : T = U) : HEq T.V U.V := by
  subst U
  rfl

theorem trial_eq (j : ℕ) :
    (F.stage j).trial.V = ((X.mesh j).pkStage k).V :=
  eq_of_heq (sameTrial (congrArg PhysicalStage.trial (X.stage_eq j)))

theorem projection_mem (u : H01 Ω) (j : ℕ) : X.pulledBack u j ∈ lifted X j := by
  refine ⟨X.computedTransported u j,?_,rfl⟩
  rw [← trial_eq X j]
  exact (F.stage j).trial.ritz_mem hd _

theorem dense_lifted (hb : Bornology.IsBounded (B : Set (E d))) :
    Dense (⋃ j : ℕ, (lifted X j : Set (H01 Ω))) := by
  intro u
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨j,hj⟩ := ((X.pulledBack_convergence hb u).eventually (gt_mem_nhds he)).exists
  exact ⟨X.pulledBack u j,mem_iUnion.mpr ⟨j,projection_mem X u j⟩,by
    rw [dist_comm,dist_eq_norm]
    exact hj⟩

structure FullLimits (H : MovingReferenceHistory X) : Prop where
  full : ∀ j, lifted X j = ((H.reference j).pkStage k).V
  nested : Monotone (lifted X)
  dense : Dense (⋃ j : ℕ, (lifted X j : Set (H01 Ω)))
  energy : DomainV5.JointEnergy X
  fullTrial : ∀ j, (F.stage j).trial.V = ((X.mesh j).pkStage k).V

theorem limits (hb : Bornology.IsBounded (B : Set (E d))) (H : MovingReferenceHistory X) :
    FullLimits X H :=
  ⟨H.lifted_full_space,fun _ _ h => H.lifted_full_spaces_nested _ _ h,
    dense_lifted X hb, DomainV5.jointEnergy X hb,trial_eq X⟩

end RitzPk.FitV8
