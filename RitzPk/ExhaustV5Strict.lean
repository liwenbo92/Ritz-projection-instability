import RitzPk.ExhaustV5Bounded

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzPk.Completion.Geometry
open Set Metric Filter
open scoped Classical Topology

theorem everyOpenStrict (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k)
    :
    ∃ L : LocalStrength, ∀ Ω : TopologicalSpace.Opens (E d),
      (Ω : Set (E d)).Nonempty → ∀ ell : ℝ, 0 < ell →
      ∃ (K : Set (E d)) (hc : IsCompact K) (hi : K ⊆ (Ω : Set (E d))),
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily Ω k hd .nonnegative (L.onSupport Ω K hc hi) ell Λ ν,
          InnerExtras k hd (L.onSupport Ω K hc hi) ell Λ ν F ∧ StrictStages F ∧
        (Bornology.IsBounded (Ω : Set (E d)) → BoundedLimit F) := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+1 := ⟨d-1,by omega⟩
  have hkp : 0 < k := by omega
  obtain ⟨I⟩ := S.canonicalInputs hkp hd
  obtain ⟨κold,hκold,hhierarchy⟩ :=
    uniform_unbounded_clearance_hierarchy_exists (by omega : 0 < n+1)
  obtain ⟨κ,hκ,hsupply⟩ :=
    S.uniformShape_unbounded_clearance_supply hkp I hd κold hκold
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
  intro Ω hne ell hell
  obtain ⟨Q,hQ⟩ := hhierarchy Ω hne
  obtain ⟨P,hc,hg,hr,hshape⟩ := hsupply Ω Q hQ.le
  obtain ⟨N,hN⟩ := P.constants.exists_unitEnergy_tail
  have hconstants : P.constants.unitEnergy = L.onSupport Ω P.K P.compact P.inAmbient := by
    simp only [StructuralConstants.unitEnergy,UnboundedClearanceSupplyData.constants,
      LocalStrength.onSupport,L,hc,hg,hr,hshape]
  refine ⟨P.K,P.compact,P.inAmbient,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨A⟩ := P.select hd ell Λ ν hell hΛ hν
  have hresult : ∃ F : StrongFamily Ω k hd .nonnegative P.constants.unitEnergy ell Λ ν,
      InnerExtras k hd P.constants.unitEnergy ell Λ ν F ∧ StrictStages F ∧
        (Bornology.IsBounded (Ω : Set (E (n+1))) → BoundedLimit F) :=
    ⟨A.family.unitEnergyTail N hN,A.unitEnergyTailExtras hk N hN,
      A.unitEnergyTail_strictNested N hN,fun hΩ => boundedLimit hΩ hne (A.unitEnergyTailExtras hk N hN)⟩
  rw [← hconstants]
  exact hresult

theorem connectedStrict (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ∃ L : LocalStrength, ∀ Ω : TopologicalSpace.Opens (E d),
      IsConnected (Ω : Set (E d)) → ∀ ell : ℝ, 0 < ell →
      ∃ (K : Set (E d)) (hc : IsCompact K) (hi : K ⊆ (Ω : Set (E d))),
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily Ω k hd .nonnegative (L.onSupport Ω K hc hi) ell Λ ν,
          Nonempty (ConnectedInnerExtras k hd (L.onSupport Ω K hc hi) ell Λ ν F) ∧ StrictStages F ∧
          (Bornology.IsBounded (Ω : Set (E d)) → BoundedLimit F) := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  obtain ⟨L,hL⟩ := connected_open_clearance_from_seed d k hd hk S
  refine ⟨L,?_⟩
  intro Ω hΩ ell hell
  obtain ⟨K,hc,hi,hK⟩ := hL Ω hΩ ell hell
  refine ⟨K,hc,hi,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,hinner,hconnected,hnested⟩ := hK Λ ν hΛ hν
  exact ⟨F,⟨{
    toInnerExtras := hinner
    connected := hconnected
    skip := 1
    skip_pos := by norm_num
    strictNested := hnested }⟩,hnested,fun hb => boundedLimit hb hΩ.nonempty hinner⟩

theorem finiteStrict (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ∃ L : LocalStrength, ∀ Ω : TopologicalSpace.Opens (E d),
      ∀ parts : FiniteComponents Ω, ∀ ell : ℝ, 0 < ell →
      ∃ (K : Set (E d)) (hc : IsCompact K) (hi : K ⊆ (Ω : Set (E d))),
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily Ω k hd .nonnegative (L.onSupport Ω K hc hi) ell Λ ν,
          Nonempty (FiniteComponentInnerExtras parts k hd
            (L.onSupport Ω K hc hi) ell Λ ν F) ∧ StrictStages F ∧
          (Bornology.IsBounded (Ω : Set (E d)) → BoundedLimit F) := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  obtain ⟨L,hL⟩ := connected_finite_open_clearance_from_seed d k hd hk S
  refine ⟨L,?_⟩
  intro Ω parts ell hell
  let P : Geometry.ConnectedOpenPartition Ω := {
    count := parts.count
    positive := parts.positive
    component := parts.component
    connected := parts.connected
    disjoint := parts.disjoint
    union_eq := parts.union_eq }
  obtain ⟨K,hc,hi,hK⟩ := hL Ω P ell hell
  refine ⟨K,hc,hi,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,hinner,U,hconnected,hdisjoint,hunion,hpart,hnested⟩ := hK Λ ν hΛ hν
  let stageParts : ∀ J, FiniteComponents (F.stage J).trial.D := fun J => {
    count := parts.count
    positive := parts.positive
    component := U J
    connected := hconnected J
    disjoint := hdisjoint J
    union_eq := hunion J }
  refine ⟨F,⟨{
    inner := hinner
    stageParts := stageParts
    labels := fun _ => Equiv.refl _
    count_eq := fun _ => rfl
    inComponent := hpart
    skip := 1
    skip_pos := by norm_num
    strictNested := hnested }⟩,hnested,?_⟩
  intro hb
  refine boundedLimit hb ?_ hinner
  rw [← parts.union_eq]
  exact (parts.connected ⟨0,parts.positive⟩).nonempty.mono (subset_iUnion _ _)

theorem johnStrict (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ∃ L : LocalStrength, ∀ Ω : TopologicalSpace.Opens (E d),
      Bornology.IsBounded (Ω : Set (E d)) → ∀ _ : JohnGeometry Ω,
      ∀ ell : ℝ, 0 < ell →
      ∃ (K : Set (E d)) (hc : IsCompact K) (hi : K ⊆ (Ω : Set (E d))),
      ∃ A : ℝ, 0 < A ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily Ω k hd .nonnegative (L.onSupport Ω K hc hi) ell Λ ν,
          Nonempty (JohnInnerExtras k hd (L.onSupport Ω K hc hi) ell Λ ν A F) ∧ StrictStages F := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  obtain ⟨L,hL⟩ := john_clearance_uniform_from_seed d k hd hk S
  refine ⟨L,?_⟩
  intro Ω hΩ john ell hell
  let D : Geometry.JohnPathData Ω := {
    center := john.center
    centerInside := john.centerInside
    constant := john.constant
    positive := john.positive
    curves := john.curves }
  obtain ⟨K,hc,hi,A,hA,hK⟩ := hL Ω hΩ D ell hell
  refine ⟨K,hc,hi,A,hA,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,hXA,hconnected,hnested,hdeep,hreverse,htwo⟩ := hK Λ ν hΛ hν
  exact ⟨F,⟨{
    connected := {
      toInnerExtras := X.toInnerExtras
      connected := hconnected
      skip := 1
      skip_pos := by norm_num
      strictNested := hnested }
    bounded := X
    boundaryConstant_le := hXA
    deep := fun J _ => hdeep J
    reverseBoundary := fun J _ => hreverse J
    twoSided := fun J _ => htwo J }⟩,hnested⟩

end RitzPk.Completion.Public
