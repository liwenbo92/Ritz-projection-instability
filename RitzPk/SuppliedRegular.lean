import RitzPk.CellwisePresentation
import RitzPk.MappedSequence
import RitzPk.SharpInverse
import RitzPk.Completion.Public.JointRegularBounds
import RitzPk.Completion.Public.RegularPhysicalPieces
import RitzPk.Completion.Public.WeakSecond
import RitzPk.Completion.Public.RegularHolderRule
import RitzPk.Completion.Public.RegularHolderInverse
import RitzPk.Completion.Public.RegularSmoothFamily
import RitzPk.Completion.Public.RegularMovingEndpoints
import RitzPk.Completion.Core.FullSpaceCertificate
import RitzPk.Completion.Public.RegularFrozenIncidence

/-!
# Direct and prepared refinement with an abstract reference complex

We invoke the cellwise reconstruction for every positive order. No
identification of the reference complex with a domain in Euclidean
space is needed. In the prepared version a single ambient map of the
physical domain, its affine reservoir and the transfer for every degree
are selected before the polynomial degree or the grading is prescribed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set Filter Completion Completion.Public
open scoped Topology Distributions NNReal
variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Direct refinement with the original volume modulus, full-space
transport, sharp physical powers and the actual instability sequence. -/
theorem strongInstabilitySupplied (hd : 2 ≤ d) (hm : 1 ≤ m)
    (P : CellwisePresentation Ω m) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω),
    ∀ ell : ℝ, 0 < ell → ∃ A B : ℕ → ℝ, (∀ r, 0 < A r ∧ 0 < B r) ∧
    ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
      (X : DirectRegularFullExtras P.initial m k hd C ell Λ ν F G)
      (W : ℕ → TestFunction Ω ℝ ⊤),
      UniformTransportBounds X.toRegularTransportExtras ∧
      InitialModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      InterstageModulusRates X.toRegularTransportExtras (oldDerivativeModulus P.initial) G.transport ∧
      ChartPowers X.mesh m ell A B ∧ MappedSequence F X.mesh W := by
  obtain ⟨a,b,_,hb,G,C,h⟩ := RegularPhysical.direct_local hd hm P.faces P.regularCell k hk
  obtain ⟨L,hL,huse⟩ := LocalReconstruction.layers hd P.initial C hb
  refine ⟨G.setLayer L hL,C,?_⟩
  intro ell hell
  obtain ⟨A,B,hAB,hpow⟩ := sharpChartPowers (by omega : 0 < d) (G.setLayer L hL) ell hell
  refine ⟨A,B,hAB,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,⟨Q⟩⟩ := h ell hell Λ ν hΛ hν
  obtain ⟨V,hV⟩ := huse Q
  let T := Q.complete hL V hV
  let X := T.direct hm hk P.regularCell
  obtain ⟨W,hW⟩ := explicit_of_mapped F X.mesh X.stage X.approximation
    X.gradientConvergence X.H01Convergence
  have hmono := volumeVariation_monotone P.initial (m := 1) le_rfl P.regularCell
  have ht := X.interstageRates
  rw [X.modulus_eq_original] at ht
  exact ⟨F,X,W,T.uniformTransportBounds hk,T.initialModulusRates hk hmono (le_refl _),
    ht,hpow X.mesh X.normalized,hW⟩

/-- Retain the actual calibrated maps and constants before choosing the
logarithmic length or the grading. -/
private theorem core_hierarchy (hd : 2 ≤ d) (hm : 1 ≤ m)
    (S : RegularRealization Ω m) (K : AffineRealizationReservoir S.toFixedRealization) :
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω),
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (D : CoreContinuation S K (a k) k hd C ell Λ ν F G),
        UniformTransportBounds D.toRegularTransportExtras ∧
        InitialModulusRates D.toRegularTransportExtras
          (oldDerivativeModulus S.toFixedRealization) G.transport ∧
        (2 ≤ m → InitialPowerRates D.toRegularTransportExtras 1 G.transport) := by
  obtain ⟨t,_,ht⟩ := volumeVariation_linear S
  have hmono := volumeVariation_monotone _ hm S.regularCell
  have h (k : ℕ) : ∃ a : ℝ, 0 < a ∧ (1 ≤ k →
      ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω),
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (D : CoreContinuation S K a k hd C ell Λ ν F G),
        UniformTransportBounds D.toRegularTransportExtras ∧
        InitialModulusRates D.toRegularTransportExtras
          (oldDerivativeModulus S.toFixedRealization) G.transport ∧
        (2 ≤ m → InitialPowerRates D.toRegularTransportExtras 1 G.transport)) := by
    by_cases hk : 1 ≤ k
    · let P := PolynomialHistory.ClosedFaces.fromVolume S
      obtain ⟨a,b,ha,hb,G,C,hC⟩ := RegularPhysical.filtered_core_local hd hm P
        (fun i => first_extension (S.regularCell i) hm) K k hk
      obtain ⟨L,hL,huse⟩ := LocalReconstruction.layers hd S.toFixedRealization C hb
      let G₀ := G.setLayer L hL
      refine ⟨a,ha,fun _ => ⟨G₀.inflate t,C,?_⟩⟩
      intro ell hell Λ ν hΛ hν
      obtain ⟨F,Q,hQ⟩ := hC ell hell Λ ν hΛ hν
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
      exact ⟨F,D,T.uniformTransportBounds hk,T.initialModulusRates hk hmono (G₀.le_inflate t),
        fun h2 => hi.quadratic G₀.transport_pos hq (ht h2)⟩
    · exact ⟨1,zero_lt_one,fun h => (hk h).elim⟩
  choose a ha hcore using h
  exact ⟨a,ha,hcore⟩

/-- A common first perturbation, with an explicit global metric bound. -/
private theorem small_preparation (hd : 2 ≤ d) (hm : 1 ≤ m)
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

/-- The same preparation works in all degrees. The later and interstage
estimates refer to the prepared volume modulus. The original transfer is
the stated composition, and is generally not close to the identity in the
limit unless the initial perturbation was trivial. -/
theorem strongInstabilityPrepared (hd : 2 ≤ d) (hm : 1 ≤ m)
    (P : CellwisePresentation Ω m) (hne : (Ω : Set (E d)).Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : FixedPreparation P.initial m,
      LipschitzWith 2 (B.homeomorphism : E d → E d) ∧
      LipschitzWith 2 (B.homeomorphism.symm : E d → E d) ∧
      (∀ x ∈ (Ω : Set (E d)), dist (B.homeomorphism x) x < ε) ∧
      (∀ x ∈ (Ω : Set (E d)), ∀ y ∈ (Ω : Set (E d)),
        dist (B.homeomorphism x-x) (B.homeomorphism y-y) ≤ ε*dist x y) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω),
      ∀ ell : ℝ, 0 < ell → ∃ A Z : ℕ → ℝ, (∀ r, 0 < A r ∧ 0 < Z r) ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (X : PreparedRegularFullExtras P.initial m B k hd C ell Λ ν F G)
        (W : ℕ → TestFunction Ω ℝ ⊤),
        (∀ j, LipschitzWith 2 (X.laterFromPrepared j).forward ∧
          LipschitzWith 2 (X.laterFromPrepared j).inverse) ∧
        (∀ j, LipschitzWith (2*2) (X.initial j).forward ∧
          LipschitzWith (2*2) (X.initial j).inverse) ∧
        (∀ i j (h : i ≤ j), LipschitzWith (2*2) (X.interstage i j h).forward ∧
          LipschitzWith (2*2) (X.interstage i j h).inverse) ∧
        ChartPowers X.mesh m ell A Z ∧ MappedSequence F X.mesh W ∧
        ∃ D : RegularTransportExtras B.prepared.toFixedRealization m k hd C ell Λ ν F,
          D.mesh = X.mesh ∧
          (∀ j, (D.initial j).forward = (X.laterFromPrepared j).forward ∧
            (D.initial j).inverse = (X.laterFromPrepared j).inverse) ∧
          (∀ i j (h : i ≤ j),
            (D.interstage i j h).forward = (X.interstage i j h).forward ∧
            (D.interstage i j h).inverse = (X.interstage i j h).inverse) ∧
          InitialModulusRates D (oldDerivativeModulus B.prepared.toFixedRealization) G.transport ∧
          (2 ≤ m → InitialPowerRates D 1 G.transport) := by
  obtain ⟨B,h2,hB,hL⟩ := small_preparation hd hm P hne hε
  obtain ⟨a,ha,hrel⟩ := core_hierarchy hd hm B.base B.core
  have hf : LipschitzWith 2 B.step.forward := h2 ▸ B.lip
  have hi : LipschitzWith 2 B.step.inverse := h2 ▸ B.invLip
  refine ⟨B.preparation hm a ha,hf,hi,hB,hL,?_⟩
  intro k hk
  obtain ⟨G,C,hC⟩ := hrel k hk
  refine ⟨G,C,?_⟩
  intro ell hell
  obtain ⟨A,Z,hAZ,hpow⟩ := sharpChartPowers (by omega : 0 < d) G ell hell
  refine ⟨A,Z,hAZ,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,D,hu,hmod,hpower⟩ := hC ell hell Λ ν hΛ hν
  let X := B.preparedFull hm a ha D
  obtain ⟨W,hW⟩ := explicit_of_mapped F X.mesh X.stage X.approximation
    X.gradientConvergence X.H01Convergence
  exact ⟨F,X,W,hu.initial,fun j => ⟨(hu.initial j).1.comp hf,hi.comp (hu.initial j).2⟩,
    hu.interstage,hpow X.mesh X.normalized,hW,D.toRegularTransportExtras,rfl,
    fun _ => ⟨rfl,rfl⟩,fun _ _ _ => ⟨rfl,rfl⟩,hmod,hpower⟩

end RitzPk
