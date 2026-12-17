import RitzPk.Completion.Core.ConnectedFiniteClearanceSelection
import RitzPk.Completion.Core.AffineConstructionInputs
import RitzPk.Completion.Core.CanonicalProduction
import RitzPk.Completion.Core.StrongFamilyEnergyTail
import RitzPk.Completion.Public.InnerDomainInterface
import RitzPk.Completion.Geometry.Approximation

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzPk.Completion.Geometry RitzPk.Completion.Public
open Set Metric Filter
open scoped Classical Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {Q : ConnectedFiniteClearanceHierarchy Ω} {P : ConnectedFiniteClearanceSupplyData Q k}
  {hd : 2 ≤ d} {ell Λ ν : ℝ}

namespace SelectedConnectedFiniteClearanceFamily
variable (A : SelectedConnectedFiniteClearanceFamily P hd ell Λ ν)

theorem affine : A.family.Affine := by
  intro J
  rw [A.stage_eq J]
  trivial

def componentDomain (J : ℕ) (i : Fin Q.partition.count) :
    TopologicalSpace.Opens (E d) :=
  Q.componentDomain (linearLevel A.n0 A.slope J) i

theorem component_connected (J : ℕ) (i : Fin Q.partition.count) :
    IsConnected (A.componentDomain J i : Set (E d)) := Q.component_connected _ i

theorem component_disjoint (J : ℕ) :
    Pairwise (fun i j => Disjoint (A.componentDomain J i : Set (E d))
      (A.componentDomain J j : Set (E d))) := Q.component_disjoint _

theorem component_union (J : ℕ) :
    (⋃ i, (A.componentDomain J i : Set (E d))) =
      ((A.family.stage J).trial.D : Set (E d)) := by
  rw [A.stage_eq J]
  exact (Q.domain_eq_union _).symm

theorem component_in_part (J : ℕ) (i : Fin Q.partition.count) :
    (A.componentDomain J i : Set (E d)) ⊆ (Q.partition.component i : Set (E d)) :=
  Q.component_in_part _ i

theorem compactStage (J : ℕ) :
    IsCompact (closure ((A.family.stage J).trial.D : Set (E d))) := by
  rw [A.stage_eq J]
  exact Q.compact _

theorem strictInner (J : ℕ) :
    closure ((A.family.stage J).trial.D : Set (E d)) ⊆ (Ω : Set (E d)) := by
  rw [A.stage_eq J]
  exact Q.inside _

theorem strictNested (J : ℕ) :
    closure ((A.family.stage J).trial.D : Set (E d)) ⊆
      ((A.family.stage (J+1)).trial.D : Set (E d)) := by
  rw [A.stage_eq J,A.stage_eq (J+1)]
  apply Q.strictNested_of_lt
  have hM := A.slope_ge_two
  simp only [linearLevel,Nat.mul_add,Nat.mul_one]
  omega

theorem domainNested : A.family.DomainNested := by
  apply monotone_nat_of_le_succ
  intro J
  exact subset_closure.trans (A.strictNested J)

theorem exhausts (K : Set (E d)) (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (E d))) :
    ∀ᶠ J in atTop, K ⊆ ((A.family.stage J).trial.D : Set (E d)) := by
  have hlev := linearLevel_tendsto A.n0 A.slope (by have := A.slope_ge_two; omega)
  filter_upwards [hlev.eventually (Q.exhausts K hK hKΩ)] with J hJ
  simpa only [A.stage_eq J] using! hJ

theorem approximation (hk : 1 ≤ k) : A.family.H01Approximation :=
  inner_affine_family_approximation Ω k hk hd .nonnegative P.constants ell Λ ν
    A.family A.affine A.exhausts

theorem gradientConvergence (hk : 1 ≤ k) : A.family.GradientConverges :=
  gradientConverges_of_H01Approximation A.family (A.approximation hk)

/-- The original graph-norm approximation and gradient-convergence
fields hold for one common finite tail of the actual constructed family. -/
def unitEnergyTailExtras (hk : 1 ≤ k) (N : ℕ)
    (hN : P.constants.sourceEnergy*(1/2 : ℝ)^N ≤ 1) :
    InnerExtras k hd P.constants.unitEnergy ell Λ ν
      (A.family.unitEnergyTail N hN) where
  affine := fun J => A.affine (J+N)
  compactStage := fun J => A.compactStage (J+N)
  strictInner := fun J => A.strictInner (J+N)
  domainNested := fun i j hij => A.domainNested (Nat.add_le_add_right hij N)
  exhausts := fun K hK hKΩ => (finiteTail_tendsto N).eventually (A.exhausts K hK hKΩ)
  approximation := fun u ε hε =>
    (finiteTail_tendsto N).eventually (A.approximation hk u ε hε)
  gradientConvergence := fun u =>
    (A.gradientConvergence hk u).comp (finiteTail_tendsto N)

/-- Strict closure nesting also belongs to the identical energy tail;
the original public record asks only for its weaker monotone inclusion. -/
theorem unitEnergyTail_strictNested (N : ℕ)
    (hN : P.constants.sourceEnergy*(1/2 : ℝ)^N ≤ 1) (J : ℕ) :
    closure (((A.family.unitEnergyTail N hN).stage J).trial.D : Set (E d)) ⊆
      (((A.family.unitEnergyTail N hN).stage (J+1)).trial.D : Set (E d)) := by
  change closure ((A.family.stage (J+N)).trial.D : Set (E d)) ⊆
    ((A.family.stage ((J+1)+N)).trial.D : Set (E d))
  simpa only [Nat.add_assoc,Nat.add_comm 1 N] using A.strictNested (J+N)

end SelectedConnectedFiniteClearanceFamily

namespace Public

/-- Actual seed-conditional producer with the complete original finite-component G11
quantifier order. LocalStrength precedes Omega and its finite partition,
including unbounded components. No hierarchy, compact exhaustion,
completed supply, approximation or final strong-family premise is added.
The support is chosen before Lambda and nu; the tail is common to all
later logarithmic powers and retains the original generation growth. -/
theorem connected_finite_open_clearance_from_seed (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k)
    (S : EnclosedSeed d k) :
    ∃ L : LocalStrength, ∀ Ω : TopologicalSpace.Opens (E d),
      ∀ parts : ConnectedOpenPartition Ω, ∀ ell : ℝ, 0 < ell →
      ∃ (K : Set (E d)) (hc : IsCompact K) (hi : K ⊆ (Ω : Set (E d))),
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily Ω k hd .nonnegative (L.onSupport Ω K hc hi) ell Λ ν,
          InnerExtras k hd (L.onSupport Ω K hc hi) ell Λ ν F ∧
          ∃ U : ℕ → Fin parts.count → TopologicalSpace.Opens (E d),
          (∀ J i, IsConnected (U J i : Set (E d))) ∧
          (∀ J, Pairwise (fun i j => Disjoint (U J i : Set (E d)) (U J j : Set (E d)))) ∧
          (∀ J, (⋃ i, (U J i : Set (E d)))=((F.stage J).trial.D : Set (E d))) ∧
          (∀ J i, (U J i : Set (E d)) ⊆ (parts.component i : Set (E d))) ∧
          (∀ J, closure ((F.stage J).trial.D : Set (E d)) ⊆
            ((F.stage (J+1)).trial.D : Set (E d))) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+1 := ⟨d-1,by omega⟩
  have hkp : 0 < k := by omega
  obtain ⟨I⟩ := S.canonicalInputs hkp hd
  obtain ⟨κold,hκold,hhierarchy⟩ :=
    uniform_connected_finite_clearance_hierarchy_exists (by omega : 0 < n+1)
  obtain ⟨κ,hκ,hsupply⟩ :=
    S.uniformShape_connected_finite_clearance_supply hkp I hd κold hκold
  let L : LocalStrength := {
    signal := I.signal/I.reaction
    growth := I.growth
    shape := κ
    energy := 1
    signal_pos := div_pos I.signal_pos I.reaction_pos
    growth_gt_one := I.growth_gt_one
    shape_pos := hκ
    energy_nonneg := by norm_num }
  refine ⟨L,?_⟩
  intro Ω parts ell hell
  obtain ⟨Q,hparts,hQ⟩ := hhierarchy Ω parts
  rcases hparts with rfl
  obtain ⟨P,hc,hg,hr,hshape⟩ := hsupply Ω Q hQ.le
  obtain ⟨N,hN⟩ := P.constants.exists_unitEnergy_tail
  have hconstants : P.constants.unitEnergy = L.onSupport Ω P.K P.compact P.inAmbient := by
    simp only [StructuralConstants.unitEnergy,ConnectedFiniteClearanceSupplyData.constants,
      LocalStrength.onSupport,L,hc,hg,hr,hshape]
  refine ⟨P.K,P.compact,P.inAmbient,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨A⟩ := P.select hd ell Λ ν hell hΛ hν
  have hresult : ∃ F : StrongFamily Ω k hd .nonnegative P.constants.unitEnergy ell Λ ν,
      InnerExtras k hd P.constants.unitEnergy ell Λ ν F ∧
      ∃ U : ℕ → Fin Q.partition.count → TopologicalSpace.Opens (E (n+1)),
      (∀ J i, IsConnected (U J i : Set (E (n+1)))) ∧
      (∀ J, Pairwise (fun i j => Disjoint (U J i : Set (E (n+1))) (U J j : Set (E (n+1))))) ∧
      (∀ J, (⋃ i, (U J i : Set (E (n+1))))=((F.stage J).trial.D : Set (E (n+1)))) ∧
      (∀ J i, (U J i : Set (E (n+1))) ⊆ (Q.partition.component i : Set (E (n+1)))) ∧
      (∀ J, closure ((F.stage J).trial.D : Set (E (n+1))) ⊆
        ((F.stage (J+1)).trial.D : Set (E (n+1)))) :=
    ⟨A.family.unitEnergyTail N hN,A.unitEnergyTailExtras hk N hN,
      fun J => A.componentDomain (J+N),
      fun J => A.component_connected (J+N),fun J => A.component_disjoint (J+N),
      fun J => A.component_union (J+N),fun J => A.component_in_part (J+N),
      A.unitEnergyTail_strictNested N hN⟩
  rw [← hconstants]
  exact hresult

end Public
end RitzPk.Completion
