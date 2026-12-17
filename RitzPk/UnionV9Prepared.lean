import RitzPk.UnionV9Row
import RitzPk.UnionV9Gather
noncomputable section
set_option autoImplicit false
namespace RitzPk.PreparedV09.CenterRun
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion RitzPk.Completion.Public RitzPk.Completion.Geometry
open PersistentReference PersistentFixed PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.Twin RegularPhysical Inputs Set Metric Filter MeasureTheory
open scoped Classical Distributions Topology NNReal ENNReal
variable {n k m : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {P : ClosedFaces Ω m} {I : Grid.InitialReservoir P.realization}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}

variable {C : StructuralConstants (n+1) Ω} {G : RegularGeometryConstants} {a b Λ' ν' : ℝ}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
def Kept {d : ℕ} {O : TopologicalSpace.Opens (E d)} (R : FixedRealization O)
    (k l : ℕ) (M : ℕ → MappedMesh O) : Prop :=
  ∃ (Z : ℕ → MappedMesh O) (p : ℕ), Origin R k l Z ∧ M = Z ∘ (fun j => 2*j+p)

theorem skip_eq (X : LocalReconstruction P.realization m F G a b) (hb : 0 < b)
    {K : AffineRealizationReservoir P.realization} (hK : X.Preserves K)
    {p : ℕ} (hg : ThinGrade F Λ' ν' p) :
    ∃ Y : LocalReconstruction P.realization m (thinFamily F hg) G a b, Y.Preserves K ∧ Y.mesh = X.mesh ∘ (fun j => 2*j+p) := by
  obtain ⟨_,hL,h⟩ := LocalReconstruction.layers hd P.realization C hb
  obtain ⟨V,hV⟩ := h X
  let T := X.complete hL V hV
  let f := fun j : ℕ => 2*j+p
  let Y : LocalReconstruction P.realization m (thinFamily F hg) G a b := {
    mesh := X.mesh ∘ f
    stage := fun j => X.stage (f j)
    compatible := fun j => X.compatible (f j)
    normalized := ⟨fun j => X.normalized.forwardRegular (f j),
      fun j => X.normalized.inverseRegular (f j),fun j => X.normalized.metric (f j),
      fun j => X.normalized.jacobian (f j),fun r hr hm j => X.normalized.forwardBound r hr hm (f j),
      fun r hr hm j => X.normalized.inverseBound r hr hm (f j)⟩
    vertex := fun j => X.vertex (f j)
    size := fun j hj => X.size (f j) (by unfold f; omega)
    changeMap := X.changeMap ∘ f
    start := restrictions (Classical.choice (T.initialSubdivision (f 0)))
    step := fun j => restrictions (Classical.choice (T.subdivision (f j) (f (j+1)) (by unfold f; omega)))
    positive := X.positive
    transportBound := X.transportBound
    value := fun j => X.value (f j)
    lip := fun j => X.lip (f j) }
  exact ⟨Y,⟨hK.support,fun j => hK.fixed (f j)⟩,rfl⟩
end RitzPk.PreparedV09.CenterRun
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.PreparedV09.CenterRun
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion RitzPk.Completion.Public RitzPk.Completion.Geometry
open PersistentReference PersistentFixed PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.Twin RegularPhysical Inputs Set Metric Filter MeasureTheory
open scoped Classical Distributions Topology NNReal ENNReal
variable {n k m : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {P : ClosedFaces Ω m} {I : Grid.InitialReservoir P.realization}
  {hd : 2 ≤ n+1} {ell Λ ν : ℝ}

variable {K : AffineRealizationReservoir P.realization}
    {C : StructuralConstants (n+1) Ω} {G : RegularGeometryConstants} {a b : ℝ} {r : ℕ}

def SiteRow.read (X : SiteRow (P := P) I K k hd C G a b ell Λ ν r) :
    Centered.ReadingAt I hd r :=
  ⟨Ω,le_rfl,k,C,ell,Λ,ν,X.F,X.chart,X.level,X.high,X.address_eq,X.V,X.contained,X.probe⟩

theorem pick (X : SiteRow (P := P) I K k hd C G a b ell Λ ν r) (hb : 0 < b)
    (u : H01 Ω) (win : X.read.Wins u) {Λ' ν' : ℝ}
    (hΛ : 0 < Λ') (hl : Λ' ≤ Λ) (hν : 1 < ν) (hn : ν ≤ ν') :
    ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ' ν', FixedInputGrowth F u ∧
      ∃ Q : LocalReconstruction P.realization m F G a b, Q.Preserves K ∧ Kept P.realization k m Q.mesh := by
  obtain ⟨p,hp⟩ := win
  obtain ⟨l,hg,hlp⟩ := ((grade (P := P) X.Q hΛ hl hν hn).and (eventually_ge_atTop p)).exists
  have hu : H01_inclusion (le_refl Ω) u = u := by rfl
  have hs : ThinSignal X.F (H01_inclusion (le_refl Ω) u) l := hp l hlp
  rw [hu] at hs
  obtain ⟨Y,hY,hM⟩ := skip_eq (P := P) X.Q hb X.keep hg
  exact ⟨thinFamily X.F hg,thin_growth hg u hs,Y,hY,X.Q.mesh,l,X.origin,hM⟩

theorem common (hd : 2 ≤ n+1) (hd3 : 3 ≤ n+1) (hm : 1 ≤ m) (P : ClosedFaces Ω m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (K : AffineRealizationReservoir P.realization) (he : 0 < ell) {e : ℝ} (he' : 0 < e) :
    ∃ u : CommonInput Ω (e/3), tsupport u.value ⊆ K.reservoir ∧
      ∀ k : ℕ, 1 ≤ k → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ G : RegularGeometryConstants,
      ∃ C : StructuralConstants (n+1) Ω, tsupport u.value ⊆ C.support ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν, FixedInputGrowth F u.u ∧
      ∃ Q : LocalReconstruction P.realization m F G a b, Q.Preserves K ∧ Kept P.realization k m Q.mesh := by
  obtain ⟨I,hI,haff⟩ := Active.choose_initial (by omega) P.realization K
  choose a b ha hb G C hC rows using fun s : ℕ => site_rows hd hm P reg K I hI haff (s+1) (by omega)
  let R (r : ℕ) := Classical.choice (rows (Nat.unpair r).1 r ell (demand (Nat.unpair r).2)
    (slope (Nat.unpair r).2) he (demand_pos _) (slope_gt_one _))
  let L : Centered.Gather I hd := ⟨fun r => (R r).read⟩
  let u := L.datum hd3 he'
  have hu : tsupport u.value ⊆ I.support := L.datum_support hd3 he'
  refine ⟨u,hu.trans hI,?_⟩
  rintro (_|s) hk
  · omega
  refine ⟨a s,b s,ha s,hb s,G s,C s,by rw [hC]; exact hu,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨t,hl,hn⟩ := Twin.cofinal (Λ := Λ) hν
  have h := pick (R (Nat.pair s t)) (hb _) u.u (L.signal_tail hd3 he' _) hΛ
    (by rw [Nat.unpair_pair]; exact hl) (slope_gt_one _) (ν' := ν)
    (by rw [Nat.unpair_pair]; exact hn)
  rw [Nat.unpair_pair] at h
  exact h
end RitzPk.PreparedV09.CenterRun
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.PreparedV09.CenterRun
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
        FixedInputGrowth F u.u ∧ Kept S.toFixedRealization k m D.mesh ∧ UniformTransportBounds D.toRegularTransportExtras ∧
        InitialModulusRates D.toRegularTransportExtras
          (oldDerivativeModulus S.toFixedRealization) G.transport ∧
        (2 ≤ m → InitialPowerRates D.toRegularTransportExtras 1 G.transport) := by
  have joint : ∃ u : CommonInput Ω (e/3), tsupport u.value ⊆ K.reservoir ∧
      ∀ k : ℕ, 1 ≤ k → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ G : RegularGeometryConstants,
      ∃ C : StructuralConstants d Ω, tsupport u.value ⊆ C.support ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν, FixedInputGrowth F u.u ∧
      ∃ Q : LocalReconstruction S.toFixedRealization m F G a b, Q.Preserves K ∧ Kept S.toFixedRealization k m Q.mesh := by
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
        FixedInputGrowth F u.u ∧ Kept S.toFixedRealization k m D.mesh ∧ UniformTransportBounds D.toRegularTransportExtras ∧
        InitialModulusRates D.toRegularTransportExtras
          (oldDerivativeModulus S.toFixedRealization) G.transport ∧
        (2 ≤ m → InitialPowerRates D.toRegularTransportExtras 1 G.transport)) := by
    by_cases hk : 1 ≤ k
    · obtain ⟨a,b,ha,hb,G,C,hs,hC⟩ := rows k hk
      obtain ⟨L,hL,huse⟩ := LocalReconstruction.layers hd S.toFixedRealization C hb
      let G₀ := G.setLayer L hL
      refine ⟨a,ha,fun _ => ⟨G₀.inflate t,C,hs,?_⟩⟩
      intro Λ ν hΛ hν
      obtain ⟨F,win,Q,hQ,recQ⟩ := hC Λ ν hΛ hν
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
      exact ⟨F,D,win,recQ,T.uniformTransportBounds hk,T.initialModulusRates hk hmono (G₀.le_inflate t),
        fun h2 => hi.quadratic G₀.transport_pos hq (ht h2)⟩
    · exact ⟨1,zero_lt_one,fun h => (hk h).elim⟩
  choose a ha hcore using h
  exact ⟨u,hu,a,ha,hcore⟩

end RitzPk.PreparedV09.CenterRun
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.PreparedV09.CenterRun
open RitzPk.Completion.Inputs
open RitzMain.Analysis.Sobolev Set Filter Completion Completion.Public
open scoped Topology Distributions NNReal
variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open Metric
theorem prepared_common (hd : 2 ≤ d) (hd3 : 3 ≤ d) (hm : 1 ≤ m)
    (P : CellwisePresentation Ω m) (hne : (Ω : Set (E d)).Nonempty)
    (ε : ℝ) (hε : 0 < ε) (ell : ℝ) (hell : 0 < ell) :
    ∃ B : FixedPreparation P.initial m,
      LipschitzWith 2 (B.homeomorphism : E d → E d) ∧
      LipschitzWith 2 (B.homeomorphism.symm : E d → E d) ∧
      (∀ x ∈ (Ω : Set (E d)), dist (B.homeomorphism x) x < ε) ∧
      (∀ x ∈ (Ω : Set (E d)), ∀ y ∈ (Ω : Set (E d)),
        dist (B.homeomorphism x-x) (B.homeomorphism y-y) ≤ ε*dist x y) ∧
      ∃ u : CommonInput Ω (ε/3), tsupport u.value ⊆ B.reservoir ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω) (H : ℝ → ℝ),
      tsupport u.value ⊆ C.support ∧ (∀ β, 0 < H β) ∧
      ∃ A Z : ℕ → ℝ, (∀ r, 0 < A r ∧ 0 < Z r) ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (X : PreparedRegularFullExtras P.initial m B k hd C ell Λ ν F G)
        (W : ℕ → TestFunction Ω ℝ ⊤),
        FixedInputGrowth F u.u ∧ Kept B.prepared.toFixedRealization k m X.mesh ∧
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
  obtain ⟨u,hu₀,a,ha,hrel⟩ := common_core hd hd3 hm hell hε B.base B.core
  have hf : LipschitzWith 2 B.step.forward := h2 ▸ B.lip
  have hi : LipschitzWith 2 B.step.inverse := h2 ▸ B.invLip
  refine ⟨B.preparation hm a ha,hf,hi,hB,hL,u,hu₀,?_⟩
  intro k hk
  obtain ⟨G,C,hs,hC⟩ := hrel k hk
  obtain ⟨H,hH,hβ⟩ := budget B.base.toFixedRealization G
  refine ⟨G,C,H,hs,hH,?_⟩
  obtain ⟨A,Z,hAZ,hpow⟩ := sharpChartPowers (by omega : 0 < d) G ell hell
  refine ⟨A,Z,hAZ,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,D,win,hrec,hu,hmod,hpower⟩ := hC Λ ν hΛ hν
  let X := B.preparedFull hm a ha D
  obtain ⟨W,hW⟩ := explicit_of_mapped F X.mesh X.stage X.approximation
    X.gradientConvergence X.H01Convergence
  refine ⟨F,X,W,win,hrec,hu.initial,fun j => ⟨(hu.initial j).1.comp hf,hi.comp (hu.initial j).2⟩,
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
