import RitzPk.FitV8Pairs
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric
open RitzPk.Completion.Inputs
open scoped Topology Distributions ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open SuppliedLocalized
def LocalizedCatalogue (collection : ℕ → P27FamilyEntry Ω)
    (hd : 2 ≤ d) (ε : ℝ) : Prop :=
  ∃ center : E d, ∃ radius : ℝ, 0 < radius ∧
    closedBall center radius ⊆ (Ω : Set (E d)) ∧
    ∃ U : CommonInput Ω ε,
      U.accumulation = center ∧ tsupport U.value ⊆ closedBall center (radius/2) ∧
      (∀ x, U.value x ≤ 1) ∧
      ‖H01_gradient Ω U.u‖ < ε ∧
      ‖H01_gradient Ω U.u‖^2 ≤ (min 1 ε)^2/9 ∧
      ∀ a k : ℕ, 1 ≤ k → BandBanks.SeparatedPair (collection a) U
        (closedBall center (radius/2)) k hd

set_option maxHeartbeats 2200000 in
theorem localized_catalogue (hd3 : 3 ≤ d)
    (hne : (Ω : Set (E d)).Nonempty) (collection : ℕ → P27FamilyEntry Ω)
    (ε : ℝ) (hε : 0 < ε) :
    LocalizedCatalogue collection (by omega) ε := by
  let ambient (a : ℕ) := (collection a).ambient
  let B (a : ℕ) : SuppliedMappedFamily (ambient a) := (collection a).family
  let q (a : ℕ) := (collection a).geometryDegree
  let P (a : ℕ) : ControlledPolynomialSupply Ω (B a) (q a) := (collection a).control
  let ell (a : ℕ) := (collection a).ell
  let D (a : ℕ) : DyadicSupply (B a) (ell a) := (collection a).dyadic
  obtain ⟨G,H,_,_⟩ := movingBandHosts_exists (by omega : 0 < d) hne ambient B q ell P D
  let hd : 2 ≤ d := by omega
  let A := bandBanksOfSelections hd G ambient B q P H
  let U := A.requestedInput ε hε hd3
  obtain ⟨hc,hs,hv,hen,hsq⟩ := A.requestedInput_properties ε hε hd3
  refine ⟨G.center,G.radius,G.positive,G.inside,U,hc,hs,hv,hen,hsq,?_⟩
  intro a k hk
  cases k with
  | zero => omega
  | succ k =>
    have hpair : ∀ s : ℕ, BandBanks.SeparatedPair (collection (Nat.unpair s).2)
        U G.common ((Nat.unpair s).1+1) hd := by
      intro s
      let e := collection (Nat.unpair s).2
      exact A.separated_pair hd3 ε hε s e.ell e.ell_pos e.geometryDegree_pos e.dyadic e.subpower
    have h := hpair (Nat.pair k a)
    rw [Nat.unpair_pair] at h
    exact h

theorem countable_backgrounds (hd3 : 3 ≤ d) (hne : (Ω : Set (E d)).Nonempty)
    (collection : ℕ → RawSupply.Data Ω) (ε : ℝ) (hε : 0 < ε) :
    LocalizedCatalogue (fun a => (collection a).entry (by omega)) (by omega) ε :=
  localized_catalogue hd3 hne _ ε hε

end RitzPk.Completion.Public
