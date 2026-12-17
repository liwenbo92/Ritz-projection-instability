import RitzPk.SiteV9Table
noncomputable section
set_option autoImplicit false
namespace RitzPk.PreparedV09
open RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev Set Filter Completion Completion.Public
open scoped Topology Distributions NNReal
variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem common_core (hd : 2 ≤ d) (hd3 : 3 ≤ d) (hm : 1 ≤ m)
    {ell e : ℝ} (hell : 0 < ell) (he : 0 < e)
    (S : RegularRealization Ω m) (K : AffineRealizationReservoir S.toFixedRealization) :
    ∃ u : CommonInput Ω (e/3), tsupport u.value ⊆ K.reservoir ∧
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω),
      tsupport u.value ⊆ C.support ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (D : CoreContinuation S K (a k) k hd C ell Λ ν F G),
        FixedInputGrowth F u.u ∧ UniformTransportBounds D.toRegularTransportExtras ∧
        InitialModulusRates D.toRegularTransportExtras
          (oldDerivativeModulus S.toFixedRealization) G.transport ∧
        (2 ≤ m → InitialPowerRates D.toRegularTransportExtras 1 G.transport) := by
  have joint : ∃ u : CommonInput Ω (e/3), tsupport u.value ⊆ K.reservoir ∧
      ∀ k : ℕ, 1 ≤ k → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ G : RegularGeometryConstants,
      ∃ C : StructuralConstants d Ω, tsupport u.value ⊆ C.support ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν, FixedInputGrowth F u.u ∧
      ∃ Q : LocalReconstruction S.toFixedRealization m F G a b, Q.Preserves K := by
    cases d with
    | zero => omega
    | succ n =>
      exact common hd hd3 hm (PolynomialHistory.ClosedFaces.fromVolume S)
        (fun i => first_extension (S.regularCell i) hm) K hell he
  obtain ⟨u,hu,rows⟩ := joint
  obtain ⟨t,_,ht⟩ := volumeVariation_linear S
  have hmono := volumeVariation_monotone _ hm S.regularCell
  have h (k : ℕ) : ∃ a : ℝ, 0 < a ∧ (1 ≤ k →
      ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω),
      tsupport u.value ⊆ C.support ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (D : CoreContinuation S K a k hd C ell Λ ν F G),
        FixedInputGrowth F u.u ∧ UniformTransportBounds D.toRegularTransportExtras ∧
        InitialModulusRates D.toRegularTransportExtras
          (oldDerivativeModulus S.toFixedRealization) G.transport ∧
        (2 ≤ m → InitialPowerRates D.toRegularTransportExtras 1 G.transport)) := by
    by_cases hk : 1 ≤ k
    · obtain ⟨a,b,ha,hb,G,C,hs,hC⟩ := rows k hk
      obtain ⟨L,hL,huse⟩ := LocalReconstruction.layers hd S.toFixedRealization C hb
      let G₀ := G.setLayer L hL
      refine ⟨a,ha,fun _ => ⟨G₀.inflate t,C,hs,?_⟩⟩
      intro Λ ν hΛ hν
      obtain ⟨F,win,Q,hQ⟩ := hC Λ ν hΛ hν
      obtain ⟨V,hV⟩ := huse Q
      let T := Q.complete hL V hV
      let X := T.direct hm hk (fun i => first_extension (S.regularCell i) hm)
      have hr : RelativeEstimates (S := S) K a X :=
        ReconstructedStages.relative (S := S) (K := K) T hm hk ⟨hQ.support,hQ.fixed⟩
      have hi := T.initialModulusRates hk hmono (le_refl _)
      have hb' := X.interstageRates
      rw [X.modulus_eq_original] at hb'
      have hq : t*G₀.transport^2 ≤ (G₀.inflate t).transport := le_max_right _ _
      let D : CoreContinuation S K a k hd C ell Λ ν F (G₀.inflate t) := {
        toDirectRegularFullExtras := X.inflate t (by rw [X.modulus_eq_original]; exact hmono)
        fixedCore := hr.fixed
        quadratic := fun h2 => hb'.quadratic G₀.transport_pos hq (ht h2)
        valueAll := hr.value
        lipAll := hr.lip }
      exact ⟨F,D,win,T.uniformTransportBounds hk,T.initialModulusRates hk hmono (G₀.le_inflate t),
        fun h2 => hi.quadratic G₀.transport_pos hq (ht h2)⟩
    · exact ⟨1,zero_lt_one,fun h => (hk h).elim⟩
  choose a ha hcore using h
  exact ⟨u,hu,a,ha,hcore⟩

/-- A common first perturbation, with an explicit global metric bound. -/
theorem small_preparation (hd : 2 ≤ d) (hm : 1 ≤ m)
    (P : CellwisePresentation Ω m) (hne : (Ω : Set (E d)).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : FrozenStage P.initial m, B.L = 2 ∧
      (∀ x ∈ (Ω : Set (E d)), dist (B.step.forward x) x < ε) ∧
      ∀ x ∈ (Ω : Set (E d)), ∀ y ∈ (Ω : Set (E d)),
        dist (B.step.forward x-x) (B.step.forward y-y) ≤ ε*dist x y := by
  obtain ⟨G,C,h⟩ := strongInstabilitySupplied hd hm P 1 le_rfl
  obtain ⟨_,_,_,h'⟩ := h 1 zero_lt_one
  obtain ⟨_,X,_,hu,_⟩ := h' 1 2 zero_lt_one one_lt_two
  obtain ⟨J,⟨i,hi⟩,hv,hl⟩ := X.small_stage hne hε
  obtain ⟨K⟩ := reservoir_of_whole_cell (X.atStage J).toFixedRealization i hi
  obtain ⟨S⟩ := X.geometry.initialSubdivision J
  obtain ⟨hL,hI⟩ := hu.initial J
  exact ⟨⟨X.atStage J,K,X.initial J,S,2,hL,hI,X.geometry.initialDomain J,
    X.geometry.initialBoundary J,X.geometry.initialOutside J⟩,rfl,hv,hl⟩

end RitzPk.PreparedV09
