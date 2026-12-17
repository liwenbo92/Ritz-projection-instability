import RitzPk.RawSupplyCompletion
import RitzPk.DomainV5Motion

noncomputable section
set_option autoImplicit false
namespace RitzPk.DomainV5
open Completion Completion.Public Completion.Geometry Completion.Inputs RawSupply
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology
variable {d k : ℕ} {O B : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {ell Λ ν : ℝ} {C : StructuralConstants d B}

def BothInputs (h : O ≤ B) (F : StrongFamily B k hd .nonnegative C ell Λ ν) : Prop :=
  ∀ u : H01 O,
    Tendsto (fun j => ‖H01_inclusion h u -
      (F.stage j).ambientOperator B (F.inner j) hd (H01_inclusion h u)‖) atTop (𝓝 0) ∧
    ∀ g : ∀ j, H01 (F.stage j).trial.D,
      Tendsto (fun j => ‖H01_inclusion (F.inner j) (g j) - H01_inclusion h u‖) atTop (𝓝 0) →
      Tendsto (fun j => ‖H01_inclusion (F.inner j) ((F.stage j).trial.ritz hd (g j)) -
        H01_inclusion h u‖) atTop (𝓝 0)

theorem bothInputs {h : O ≤ B} {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (hb : Bornology.IsBounded (B : Set (E d))) (hF : OriginalDomainGradientConverges O B h F) :
    BothInputs h F := by
  obtain ⟨K,_,he⟩ := exists_H01_gradient_norm_equivalence hd B hb
  intro u
  constructor
  · apply squeeze_zero (fun _ => norm_nonneg _) (fun j => (he _).2)
    simpa only [mul_zero] using (hF u).const_mul K
  intro g hg
  let f := H01_inclusion h u
  let v (j : ℕ) := H01_inclusion (F.inner j) (g j)
  let P (j : ℕ) := (F.stage j).ambientOperator B (F.inner j) hd
  have bound (j : ℕ) : ‖H01_gradient B (P j (v j) - f)‖ ≤
      ‖v j - f‖ + ‖H01_gradient B (f - P j f)‖ := by
    letI := (F.stage j).trial.finite
    have eq : P j (v j) - f = P j (v j - f) + (P j f - f) := by rw [map_sub]; abel
    rw [eq,map_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (innerFiniteTrialRitz_gradient_norm_le (F.stage j).trial.D B
        (F.inner j) (F.stage j).trial.V hd (F.stage j).trial.bounded (v j-f)).trans
          (gradient_le_graph_norm B _)
    · rw [map_sub,map_sub,norm_sub_rev]
  have ht : Tendsto (fun j => ‖H01_gradient B (P j (v j)-f)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) bound
    simpa only [add_zero] using! hg.add (hF u)
  have eq (j : ℕ) : H01_inclusion (F.inner j) ((F.stage j).trial.ritz hd (g j)) = P j (v j) := by
    letI := (F.stage j).trial.finite
    exact (ambientTrialRitz_on_stage_input (F.stage j).trial.D B (F.inner j)
      (F.stage j).trial.V hd (F.stage j).trial.bounded (g j)).symm
  simp only [eq]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun j => (he _).2)
  simpa only [mul_zero] using ht.const_mul K

open Completion.Public.SuppliedLocalized

theorem supplied (hd : 2 ≤ d) (hne : (O : Set (E d)).Nonempty) (S : Data O) :
    ∃ H : HostSelection O (S.family (by omega)), ∀ k, 1 ≤ k →
      ∃ C : StructuralConstants d S.ambient, C.support = H.compact ∧
      ∃ G : P27CompletionConstants, ∃ A : SuppliedNormalized.InsertionConstants,
        ∀ Λ ν : ℝ, 0 < Λ → 1 < ν → ∃ Y : Finished S hd H k C G A Λ ν,
          BothInputs S.originalInside Y.family := by
  obtain ⟨H,h⟩ := M04_geometric hd hne S
  refine ⟨H,?_⟩
  intro k hk
  obtain ⟨C,hc,G,A,hY⟩ := h k hk
  refine ⟨C,hc,G,A,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨Y⟩ := hY Λ ν hΛ hν
  exact ⟨Y,bothInputs S.bounded Y.gradient⟩

theorem catalogue {E₀ : P27FamilyEntry O} {ε : ℝ} {U : CommonInput O ε}
    {G : P27CompletionConstants} {C : StructuralConstants d E₀.ambient}
    {F : StrongFamily E₀.ambient k hd .nonnegative C E₀.ell Λ ν}
    (X : PrescribedEntryExtras E₀ U G k hd C Λ ν F) :
    BothInputs E₀.control.originalInside F :=
  bothInputs E₀.control.ambientBounded X.original_gradient_convergence

end RitzPk.DomainV5
