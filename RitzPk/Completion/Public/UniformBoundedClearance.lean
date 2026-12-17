import RitzPk.Completion.Public.InnerDomainInterface
import RitzPk.Completion.Public.ClearanceApproximation
import RitzPk.Completion.Core.CanonicalProduction
import RitzPk.Completion.Core.UniformClearanceSupply
import RitzPk.Completion.Core.StrongFamilyEnergyTail
import RitzPk.Completion.Geometry.UniformClearanceHierarchy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzPk.Completion.Geometry RitzPk.Completion.Public
open Set Metric Filter
open scoped Classical Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {Q : DyadicClearanceHierarchy Ω} {P : ClearanceSupplyData Q k}
  {hd : 2≤d} {ell Λ ν : ℝ}

namespace SelectedClearanceFamily

/-- Every geometric and approximation field concerns the exact shifted
family. The shift is finite and common to all later logarithmic powers. -/
def unitEnergyTailBoundedExtras (A : SelectedClearanceFamily P hd ell Λ ν)
    (hk : 1≤k) (N : ℕ) (hN : P.constants.sourceEnergy*(1/2 : ℝ)^N≤1) :
    BoundedInnerExtras k hd P.constants.unitEnergy ell Λ ν
      (A.family.unitEnergyTail N hN) where
  affine := fun J => A.affine (J+N)
  compactStage := fun J => A.compactStage (J+N)
  strictInner := fun J => A.strictInner (J+N)
  domainNested := fun i j hij => A.domainNested (Nat.add_le_add_right hij N)
  exhausts := fun K hK hKΩ => (finiteTail_tendsto N).eventually (A.exhausts K hK hKΩ)
  approximation := fun u ε hε => (finiteTail_tendsto N).eventually (A.approximation hk u ε hε)
  gradientConvergence := fun u => (A.gradientConvergence hk u).comp (finiteTail_tendsto N)
  boundaryConstant := (Q.b+1)/Q.a
  boundaryConstant_pos := div_pos (by linarith [Q.b_pos]) Q.a_pos
  deep := fun J _ => A.deep (J+N)
  oneSidedBoundary := fun J _ _ hx => A.oneSidedBoundary (J+N) hx
  twoSidedQualitative := A.boundary_tends.comp (finiteTail_tendsto N)
  H01Convergence := fun u => (A.H01Convergence hk u).comp (finiteTail_tendsto N)

end SelectedClearanceFamily

namespace Public

/-- Actual seed-conditional G10 producer. The SAME L is chosen before
every bounded nonempty Omega; only support, onset, tail and scalar clock
are chosen later. No conclusion-bearing construction premise is added. -/
theorem bounded_clearance_uniform_from_seed (d k : ℕ) (hd : 2≤d) (hk : 1≤k)
    (S : EnclosedSeed d k) :
    ∃ L : LocalStrength, ∀ Ω : TopologicalSpace.Opens (E d),
      Bornology.IsBounded (Ω : Set (E d)) → (Ω : Set (E d)).Nonempty →
      ∀ ell : ℝ, 0<ell →
      ∃ (K : Set (E d)) (hc : IsCompact K) (hi : K ⊆ (Ω : Set (E d))),
      ∀ Λ ν : ℝ, 0<Λ → 1<ν →
        ∃ F : StrongFamily Ω k hd .nonnegative (L.onSupport Ω K hc hi) ell Λ ν,
          Nonempty (BoundedInnerExtras k hd (L.onSupport Ω K hc hi) ell Λ ν F) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+1 := ⟨d-1,by omega⟩
  have hkp : 0<k := by omega
  obtain ⟨I⟩ := S.canonicalInputs hkp hd
  obtain ⟨κold,hκold,hhierarchy⟩ :=
    uniform_clearance_hierarchy_exists (by omega : 0<n+1)
  obtain ⟨κ,hκ,hsupply⟩ := S.uniformShape_clearance_supply hkp I hd κold hκold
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
  intro Ω hΩ hne ell hell
  obtain ⟨Q,hQ⟩ := hhierarchy Ω hΩ hne
  obtain ⟨P,hc,hg,hr,hshape⟩ := hsupply Ω Q hQ.le
  obtain ⟨N,hN⟩ := P.constants.exists_unitEnergy_tail
  have hconstants : P.constants.unitEnergy = L.onSupport Ω P.K P.compact P.inAmbient := by
    simp only [StructuralConstants.unitEnergy,ClearanceSupplyData.constants,
      LocalStrength.onSupport,L,hc,hg,hr,hshape]
  refine ⟨P.K,P.compact,P.inAmbient,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨A⟩ := P.select hd ell Λ ν hell hΛ hν
  have hresult : ∃ F : StrongFamily Ω k hd .nonnegative P.constants.unitEnergy ell Λ ν,
      Nonempty (BoundedInnerExtras k hd P.constants.unitEnergy ell Λ ν F) :=
    ⟨A.family.unitEnergyTail N hN,⟨A.unitEnergyTailBoundedExtras hk N hN⟩⟩
  rw [← hconstants]
  exact hresult

end Public
end RitzPk.Completion
