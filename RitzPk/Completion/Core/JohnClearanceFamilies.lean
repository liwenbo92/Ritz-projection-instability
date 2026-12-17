import RitzPk.Completion.Core.ConnectedClearanceFamilies
import RitzPk.Completion.Geometry.JohnClearanceHierarchy

/-!
# Quantitative John bounds on the same actual strong family

The genuine retained boundary-contact cell supplies the lower bound for
the final physical maximum.  Both John directions are normalized by that
maximum, after the whole canonical insertion.  One ambient-dependent
constant is chosen before grading; local strength still precedes Omega.
The bounded ambient assumption is used explicitly for full H01 Ritz
convergence.  The original public John record is assembled separately.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzPk.Completion.Geometry RitzPk.Completion.Public Set Metric Filter
open scoped Classical Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {Q : JohnClearanceHierarchy Ω} {P : ConnectedClearanceSupplyData Q.grid k}
  {hd : 2 ≤ d} {ell Λ ν : ℝ}

namespace Geometry.JohnClearanceHierarchy
variable (Q : JohnClearanceHierarchy Ω)

def boundaryConstant : ℝ := Q.coreCoefficient/Q.grid.a
def comparisonConstant : ℝ := max Q.boundaryConstant (Q.gaugeConstant*Q.boundaryConstant)

theorem boundaryConstant_pos : 0 < Q.boundaryConstant :=
  div_pos Q.coreCoefficient_pos Q.grid.a_pos

theorem comparisonConstant_pos : 0 < Q.comparisonConstant :=
  Q.boundaryConstant_pos.trans_le (le_max_left _ _)

end Geometry.JohnClearanceHierarchy

namespace SelectedConnectedClearanceFamily
variable (A : SelectedConnectedClearanceFamily P hd ell Λ ν)

theorem john_actual_maximum_lower (J : ℕ) :
    Q.grid.a*Q.grid.scale (linearLevel A.n0 A.slope J) ≤ (A.family.stage J).maximum := by
  rw [A.stage_eq J]
  exact P.completed_maximum_lower _ (A.ready J) J

theorem john_maximum_nonneg (J : ℕ) : 0 ≤ (A.family.stage J).maximum :=
  (mul_pos Q.grid.a_pos (Q.grid.scale_pos _)).le.trans (A.john_actual_maximum_lower J)

theorem john_allowance (J : ℕ) :
    Q.coreCoefficient*Q.grid.scale (linearLevel A.n0 A.slope J) ≤
      Q.boundaryConstant*(A.family.stage J).maximum := by
  calc
    _ = Q.boundaryConstant*(Q.grid.a*Q.grid.scale (linearLevel A.n0 A.slope J)) := by
      dsimp only [JohnClearanceHierarchy.boundaryConstant]
      field_simp [Q.grid.a_pos.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (A.john_actual_maximum_lower J)
      Q.boundaryConstant_pos.le

theorem john_deep (J : ℕ) :
    deepInterior (Ω : Set (E d)) (Q.boundaryConstant*(A.family.stage J).maximum) ⊆
      ((A.family.stage J).trial.D : Set (E d)) := by
  intro x hx
  have h := Q.deep (linearLevel A.n0 A.slope J)
    ⟨hx.1,(A.john_allowance J).trans_lt hx.2⟩
  simpa only [A.stage_eq J] using! h

theorem john_oneSided (J : ℕ) {x : E d}
    (hx : x ∈ frontier ((A.family.stage J).trial.D : Set (E d))) :
    infDist x (frontier (Ω : Set (E d))) ≤
      Q.boundaryConstant*(A.family.stage J).maximum :=
  frontier_clearance_le_of_deepCore (A.strictInner J) (A.john_deep J) hx

theorem john_reverse (J : ℕ) {x : E d} (hx : x ∈ frontier (Ω : Set (E d))) :
    infDist x (frontier ((A.family.stage J).trial.D : Set (E d))) ≤
      Q.comparisonConstant*(A.family.stage J).maximum := by
  have h := Q.reverse (linearLevel A.n0 A.slope J) hx
  have h' : infDist x (frontier ((A.family.stage J).trial.D : Set (E d))) ≤
      Q.gaugeConstant*(Q.coreCoefficient*Q.grid.scale (linearLevel A.n0 A.slope J)) := by
    simpa only [A.stage_eq J,mul_assoc] using! h
  calc
    _ ≤ Q.gaugeConstant*(Q.coreCoefficient*Q.grid.scale (linearLevel A.n0 A.slope J)) := h'
    _ ≤ Q.gaugeConstant*(Q.boundaryConstant*(A.family.stage J).maximum) :=
      mul_le_mul_of_nonneg_left (A.john_allowance J) Q.gaugeConstant_pos.le
    _ = (Q.gaugeConstant*Q.boundaryConstant)*(A.family.stage J).maximum := by ring
    _ ≤ Q.comparisonConstant*(A.family.stage J).maximum :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (A.john_maximum_nonneg J)

theorem john_twoSided (J : ℕ) :
    hausdorffDist (frontier ((A.family.stage J).trial.D : Set (E d)))
      (frontier (Ω : Set (E d))) ≤ Q.comparisonConstant*(A.family.stage J).maximum := by
  have h := Q.twoSided (linearLevel A.n0 A.slope J)
  have h' : hausdorffDist (frontier ((A.family.stage J).trial.D : Set (E d)))
      (frontier (Ω : Set (E d))) ≤
      Q.gaugeConstant*(Q.coreCoefficient*Q.grid.scale (linearLevel A.n0 A.slope J)) := by
    simpa only [A.stage_eq J,mul_assoc] using! h
  calc
    _ ≤ Q.gaugeConstant*(Q.coreCoefficient*Q.grid.scale (linearLevel A.n0 A.slope J)) := h'
    _ ≤ Q.gaugeConstant*(Q.boundaryConstant*(A.family.stage J).maximum) :=
      mul_le_mul_of_nonneg_left (A.john_allowance J) Q.gaugeConstant_pos.le
    _ = (Q.gaugeConstant*Q.boundaryConstant)*(A.family.stage J).maximum := by ring
    _ ≤ Q.comparisonConstant*(A.family.stage J).maximum :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (A.john_maximum_nonneg J)

theorem john_comparison_deep (J : ℕ) :
    deepInterior (Ω : Set (E d)) (Q.comparisonConstant*(A.family.stage J).maximum) ⊆
      ((A.family.stage J).trial.D : Set (E d)) := by
  intro x hx
  apply A.john_deep J
  refine ⟨hx.1,?_⟩
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (A.john_maximum_nonneg J)).trans_lt hx.2

theorem john_boundary_tends : Tendsto
    (fun J => hausdorffDist (frontier ((A.family.stage J).trial.D : Set (E d)))
      (frontier (Ω : Set (E d)))) atTop (𝓝 0) := by
  have hlevel := linearLevel_tendsto A.n0 A.slope (by have := A.slope_ge_two; omega)
  simpa only [Function.comp_def,A.stage_eq] using! Q.boundary_tends.comp hlevel

def johnUnitEnergyTailBoundedExtras (hk : 1 ≤ k) (N : ℕ)
    (hN : P.constants.sourceEnergy*(1/2 : ℝ)^N ≤ 1) :
    BoundedInnerExtras k hd P.constants.unitEnergy ell Λ ν
      (A.family.unitEnergyTail N hN) where
  toInnerExtras := A.unitEnergyTailExtras hk N hN
  boundaryConstant := Q.boundaryConstant
  boundaryConstant_pos := Q.boundaryConstant_pos
  deep := fun J _ => A.john_deep (J+N)
  oneSidedBoundary := fun J _ _ hx => A.john_oneSided (J+N) hx
  twoSidedQualitative := A.john_boundary_tends.comp (finiteTail_tendsto N)
  H01Convergence := fun u =>
    (H01Converges_of_H01Approximation A.family Q.bounded (A.approximation hk) u).comp (finiteTail_tendsto N)

end SelectedConnectedClearanceFamily

namespace Public

theorem john_clearance_uniform_from_seed (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k)
    (S : EnclosedSeed d k) :
    ∃ L : LocalStrength, ∀ Ω : TopologicalSpace.Opens (E d),
      Bornology.IsBounded (Ω : Set (E d)) → ∀ D : JohnPathData Ω,
      ∀ ell : ℝ, 0<ell →
      ∃ (K : Set (E d)) (hc : IsCompact K) (hi : K ⊆ (Ω : Set (E d))),
      ∃ B : ℝ, 0<B ∧ ∀ Λ ν : ℝ, 0<Λ → 1<ν →
        ∃ F : StrongFamily Ω k hd .nonnegative (L.onSupport Ω K hc hi) ell Λ ν,
        ∃ X : BoundedInnerExtras k hd (L.onSupport Ω K hc hi) ell Λ ν F,
          X.boundaryConstant≤B ∧
          (∀ J, IsConnected ((F.stage J).trial.D : Set (E d))) ∧
          (∀ J, closure ((F.stage J).trial.D : Set (E d)) ⊆
            ((F.stage (J+1)).trial.D : Set (E d))) ∧
          (∀ J, deepInterior (Ω : Set (E d)) (B*(F.stage J).maximum) ⊆
            ((F.stage J).trial.D : Set (E d))) ∧
          (∀ J x, x∈frontier (Ω : Set (E d)) →
            infDist x (frontier ((F.stage J).trial.D : Set (E d))) ≤ B*(F.stage J).maximum) ∧
          (∀ J, hausdorffDist (frontier ((F.stage J).trial.D : Set (E d)))
            (frontier (Ω : Set (E d))) ≤ B*(F.stage J).maximum) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+1 := ⟨d-1,by omega⟩
  have hkp : 0<k := by omega
  obtain ⟨I⟩ := S.canonicalInputs hkp hd
  obtain ⟨κold,hκold,hhierarchy⟩ := uniform_john_clearance_hierarchy_exists hd
  obtain ⟨κ,hκ,hsupply⟩ := S.uniformShape_connected_clearance_supply hkp I hd κold hκold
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
  intro Ω hΩ D ell hell
  obtain ⟨Q,hQ⟩ := hhierarchy Ω hΩ D
  obtain ⟨P,hc,hg,hr,hshape⟩ := hsupply Ω Q.grid hQ.le
  obtain ⟨N,hN⟩ := P.constants.exists_unitEnergy_tail
  have hconstants : P.constants.unitEnergy=L.onSupport Ω P.K P.compact P.inAmbient := by
    simp only [StructuralConstants.unitEnergy,ConnectedClearanceSupplyData.constants,
      LocalStrength.onSupport,L,hc,hg,hr,hshape]
  refine ⟨P.K,P.compact,P.inAmbient,Q.comparisonConstant,Q.comparisonConstant_pos,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨A⟩ := P.select hd ell Λ ν hell hΛ hν
  let F := A.family.unitEnergyTail N hN
  let X := A.johnUnitEnergyTailBoundedExtras hk N hN
  have hresult : ∃ F : StrongFamily Ω k hd .nonnegative P.constants.unitEnergy ell Λ ν,
      ∃ X : BoundedInnerExtras k hd P.constants.unitEnergy ell Λ ν F,
        X.boundaryConstant≤Q.comparisonConstant ∧
        (∀ J, IsConnected ((F.stage J).trial.D : Set (E (n+1)))) ∧
        (∀ J, closure ((F.stage J).trial.D : Set (E (n+1))) ⊆
          ((F.stage (J+1)).trial.D : Set (E (n+1)))) ∧
        (∀ J, deepInterior (Ω : Set (E (n+1))) (Q.comparisonConstant*(F.stage J).maximum) ⊆
          ((F.stage J).trial.D : Set (E (n+1)))) ∧
        (∀ J x, x∈frontier (Ω : Set (E (n+1))) →
          infDist x (frontier ((F.stage J).trial.D : Set (E (n+1)))) ≤
            Q.comparisonConstant*(F.stage J).maximum) ∧
        (∀ J, hausdorffDist (frontier ((F.stage J).trial.D : Set (E (n+1))))
          (frontier (Ω : Set (E (n+1)))) ≤ Q.comparisonConstant*(F.stage J).maximum) :=
    ⟨F,X,le_max_left _ _,fun J => A.connected (J+N),
      A.unitEnergyTail_strictNested N hN,fun J => A.john_comparison_deep (J+N),
      fun J _ hx => A.john_reverse (J+N) hx,fun J => A.john_twoSided (J+N)⟩
  rw [← hconstants]
  exact hresult

end Public
end RitzPk.Completion
