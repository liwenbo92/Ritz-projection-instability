import RitzPk.UnionV9Prepared
noncomputable section
set_option autoImplicit false
namespace RitzPk.PreparedV09.CenterRun
open RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev Set Filter Completion Completion.Public
open scoped Topology Distributions NNReal
variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem variable_core (hd : 2 ≤ d) (hm : 1 ≤ m)
    (S : RegularRealization Ω m) (K : AffineRealizationReservoir S.toFixedRealization) :
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ ∀ k : ℕ, 1 ≤ k →
    ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω),
      ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (D : CoreContinuation S K (a k) k hd C ell Λ ν F G),
        Origin S.toFixedRealization k m D.mesh ∧ UniformTransportBounds D.toRegularTransportExtras ∧
        InitialModulusRates D.toRegularTransportExtras
          (oldDerivativeModulus S.toFixedRealization) G.transport ∧
        (2 ≤ m → InitialPowerRates D.toRegularTransportExtras 1 G.transport) := by
  have rows (k : ℕ) (hk : 1 ≤ k) :
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ G : RegularGeometryConstants,
      ∃ C : StructuralConstants d Ω, ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
      ∃ Q : LocalReconstruction S.toFixedRealization m F G a b, Q.Preserves K ∧
        Origin S.toFixedRealization k m Q.mesh := by
    cases d with
    | zero => omega
    | succ n =>
      let P := PolynomialHistory.ClosedFaces.fromVolume S
      obtain ⟨I,hI,haff⟩ := RegularPhysical.Active.choose_initial (by omega) P.realization K
      obtain ⟨a,b,ha,hb,G,C,_,h⟩ := site_rows hd hm P (fun i => first_extension
        (S.regularCell i) hm) K I hI haff k hk
      refine ⟨a,b,ha,hb,G,C,?_⟩
      intro ell Λ ν hell hΛ hν
      obtain ⟨R⟩ := h 0 ell Λ ν hell hΛ hν
      exact ⟨R.F,R.Q,R.keep,R.origin⟩
  obtain ⟨t,_,ht⟩ := volumeVariation_linear S
  have hmono := volumeVariation_monotone _ hm S.regularCell
  have h (k : ℕ) : ∃ a : ℝ, 0 < a ∧ (1 ≤ k →
      ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω),
      ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (D : CoreContinuation S K a k hd C ell Λ ν F G),
        Origin S.toFixedRealization k m D.mesh ∧ UniformTransportBounds D.toRegularTransportExtras ∧
        InitialModulusRates D.toRegularTransportExtras
          (oldDerivativeModulus S.toFixedRealization) G.transport ∧
        (2 ≤ m → InitialPowerRates D.toRegularTransportExtras 1 G.transport)) := by
    by_cases hk : 1 ≤ k
    · obtain ⟨a,b,ha,hb,G,C,hC⟩ := rows k hk
      obtain ⟨L,hL,huse⟩ := LocalReconstruction.layers hd S.toFixedRealization C hb
      let G₀ := G.setLayer L hL
      refine ⟨a,ha,fun _ => ⟨G₀.inflate t,C,?_⟩⟩
      intro ell Λ ν hell hΛ hν
      obtain ⟨F,Q,hQ,recQ⟩ := hC ell Λ ν hell hΛ hν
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
      exact ⟨F,D,recQ,T.uniformTransportBounds hk,T.initialModulusRates hk hmono (G₀.le_inflate t),
        fun h2 => hi.quadratic G₀.transport_pos hq (ht h2)⟩
    · exact ⟨1,zero_lt_one,fun h => (hk h).elim⟩
  choose a ha hcore using h
  exact ⟨a,ha,hcore⟩

open Metric
theorem prepared_all (hd : 2 ≤ d) (hm : 1 ≤ m)
    (P : CellwisePresentation Ω m) (hne : (Ω : Set (E d)).Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : FixedPreparation P.initial m,
      LipschitzWith 2 (B.homeomorphism : E d → E d) ∧
      LipschitzWith 2 (B.homeomorphism.symm : E d → E d) ∧
      (∀ x ∈ (Ω : Set (E d)), dist (B.homeomorphism x) x < ε) ∧
      (∀ x ∈ (Ω : Set (E d)), ∀ y ∈ (Ω : Set (E d)),
        dist (B.homeomorphism x-x) (B.homeomorphism y-y) ≤ ε*dist x y) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω) (H : ℝ → ℝ),
      (∀ β, 0 < H β) ∧ ∀ ell : ℝ, 0 < ell →
      ∃ A Z : ℕ → ℝ, (∀ r, 0 < A r ∧ 0 < Z r) ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (X : PreparedRegularFullExtras P.initial m B k hd C ell Λ ν F G)
        (W : ℕ → TestFunction Ω ℝ ⊤),
        Origin B.prepared.toFixedRealization k m X.mesh ∧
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
          (2 ≤ m → InitialPowerRates D 1 G.transport) ∧
          ∀ β, VolumeExponent B.prepared.toFixedRealization β →
            InitialPowerRates D β (H β) ∧ InterstagePowerRates X.toRegularTransportExtras β (H β) := by
  obtain ⟨B,h2,hB,hL⟩ := small_preparation hd hm P hne hε
  obtain ⟨a,ha,hrel⟩ := variable_core hd hm B.base B.core
  have hf : LipschitzWith 2 B.step.forward := h2 ▸ B.lip
  have hi : LipschitzWith 2 B.step.inverse := h2 ▸ B.invLip
  refine ⟨B.preparation hm a ha,hf,hi,hB,hL,?_⟩
  intro k hk
  obtain ⟨G,C,hC⟩ := hrel k hk
  obtain ⟨H,hH,hβ⟩ := budget B.base.toFixedRealization G
  refine ⟨G,C,H,hH,?_⟩
  intro ell hell
  obtain ⟨A,Z,hAZ,hpow⟩ := sharpChartPowers (by omega : 0 < d) G ell hell
  refine ⟨A,Z,hAZ,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,D,hrec,hu,hmod,hpower⟩ := hC ell Λ ν hell hΛ hν
  let X := B.preparedFull hm a ha D
  obtain ⟨W,hW⟩ := explicit_of_mapped F X.mesh X.stage X.approximation
    X.gradientConvergence X.H01Convergence
  refine ⟨F,X,W,hrec,hu.initial,fun j => ⟨(hu.initial j).1.comp hf,hi.comp (hu.initial j).2⟩,
    hu.interstage,hpow X.mesh X.normalized,hW,D.toRegularTransportExtras,rfl,
    fun _ => ⟨rfl,rfl⟩,fun _ _ _ => ⟨rfl,rfl⟩,hmod,hpower,?_⟩
  intro β hb
  have hs (M : MappedMesh Ω) := hβ β hb M
    (Geometry.FixedChart.diameters_pos (by omega : 0 < d) M).2
  have ht := X.interstageRates
  exact ⟨⟨fun j x hx => (hmod.value j x hx).trans (hs _).1,
    fun j x hx y hy => (hmod.lip j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (hs _).2 dist_nonneg),
    fun j x hx => (hmod.inverseValue j x hx).trans (hs _).1,
    fun j x hx y hy => (hmod.inverseLip j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (hs _).2 dist_nonneg)⟩,
    ⟨fun i j hij x hx => (ht.value i j hij x hx).trans (hs _).1,
      fun i j hij x hx y hy => (ht.lipschitz i j hij x hx y hy).trans
        (mul_le_mul_of_nonneg_right (hs _).2 dist_nonneg),
      fun i j hij x hx => (ht.inverseValue i j hij x hx).trans (hs _).1,
      fun i j hij x hx y hy => (ht.inverseLipschitz i j hij x hx y hy).trans
        (mul_le_mul_of_nonneg_right (hs _).2 dist_nonneg)⟩⟩
end RitzPk.PreparedV09.CenterRun
end
