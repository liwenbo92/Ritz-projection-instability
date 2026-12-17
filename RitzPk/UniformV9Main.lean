import RitzPk.MildV9Main

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Tangent
open RitzMain.Analysis.Sobolev Set Metric Completion Completion.Public Filter
open Completion.Public.PolynomialHistory.NodalImage
open scoped NNReal Topology Classical
variable {d q k : ℕ} {Ω B : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
    {C : StructuralConstants d B} {ell Λ ν : ℝ} {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)

def uniformStep (R : ℝ) (j : ℕ) (W : E d ≃ₜ E d) (a : ℝ) : Prop :=
  let D := ((F.stage j).trial.D : Set (E d))
  EqOn W id (ball 0 R)ᶜ ∧
    EqOn W (X.globalHomeomorphism j) (closure (Ω : Set (E d))) ∧
    EqOn W.symm (X.globalHomeomorphism j).symm (closure D) ∧
    W '' (Ω : Set (E d)) = D ∧ LipschitzWith 2 W ∧ LipschitzWith 2 W.symm ∧
    (∀ x, dist (W x) x ≤ a*(F.stage j).maximum) ∧
    (∀ x y, dist (W x-x) (W y-y) ≤ a*dist x y)

theorem single_sequence (h : SmallPosition X)
    (base : ∃ R : ℝ, ∀ j, ∃ W : E d ≃ₜ E d, EqOn W id (ball 0 R)ᶜ ∧
        EqOn W (X.globalHomeomorphism j) (closure (Ω : Set (E d))) ∧
        EqOn W.symm (X.globalHomeomorphism j).symm (closure ((F.stage j).trial.D : Set (E d))) ∧
        W '' (Ω : Set (E d)) = ((F.stage j).trial.D : Set (E d)) ∧
        LipschitzWith 2 W ∧ LipschitzWith 2 W.symm ∧
        (∀ x, dist (W x) x ≤ (F.stage j).maximum) ∧
        (∀ x y, dist (W x-x) (W y-y) ≤ dist x y)) :
    ∃ (R : ℝ) (W : ℕ → E d ≃ₜ E d) (a : ℕ → ℝ), Tendsto a atTop (𝓝 0) ∧
      ∀ j, 0 < a j ∧ a j ≤ 1 ∧ uniformStep X R j (W j) (a j) := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨b,hb⟩ := base
  let u : ℕ → ℝ := fun i => 1 / ((i : ℝ)+1)
  let P := fun j i : ℕ => ∃ W, uniformStep X (max b r) j W (u i)
  have hz (j : ℕ) : P j 0 := by
    obtain ⟨W,ho,hf,hi,hm,hw,ha,h₁,h₂⟩ := hb j
    refine ⟨W,ho.mono (compl_subset_compl.mpr (ball_subset_ball (le_max_left _ _))),
      hf,hi,hm,hw,ha,?_,?_⟩
    · simpa [u] using h₁
    · simpa [u] using h₂
  have he (i : ℕ) : ∀ᶠ j in atTop, P j i := by
    filter_upwards [hr (u i) (by unfold u; positivity)] with j hj
    obtain ⟨_,_,W,ho,rest⟩ := hj
    exact ⟨W,ho.mono (compl_subset_compl.mpr (ball_subset_ball (le_max_right _ _))),rest⟩
  let f := fun j => Nat.findGreatest (P j) j
  have ht : Tendsto f atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro i
    filter_upwards [eventually_ge_atTop i,he i] with j hj hp
    exact Nat.le_findGreatest hj hp
  have hsel (j : ℕ) : P j (f j) := Nat.findGreatest_spec (Nat.zero_le _) (hz j)
  unfold P at hsel
  choose W hW using hsel
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨max b r,W,u ∘ f,hu.comp ht,fun j => ⟨?_,?_,hW j⟩⟩
  · simp only [Function.comp_apply,u]
    positivity
  · simp only [Function.comp_apply,u]
    exact div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg _))

end RitzPk.FitV9.Tangent
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Tangent
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

open NodalImage NodalImage.Tangent
variable {N : ℕ}
def Uniform (hd : 2 ≤ n+1) {R : FixedRealization Ω} (I : Grid.InitialReservoir R)
    (Z : Centered.Roots I) : Prop :=
    ∃ (B : TopologicalSpace.Opens (E (n+1))),
    Tube.Fold.History R Z.order ∧ Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∀ q : ℕ, 1 ≤ q → ∀ ell : ℝ, 0 < ell →
    ∃ (L : Bank I q hd B ell) (T : Plan (n+1)), Full Ω q T ∧
    ∀ ε : ℝ, 0 < ε → ∃ u : H01 Ω, Common Ω ε I.support u ∧
    ∀ (s : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
    ∃ (r t : ℕ) (D : SharedRow I q (s+1) hd (L.C s) (L.G s) (L.H s) ell
          (demand t) (slope t) r)
      (m : ℕ) (hg : ThinGrade D.family Λ ν m),
      let X := thinExtras D.data.motion hg
      let F := thinFamily D.family hg
      Follows T X (fun j => D.level (2*j+m)) (L.H s).coarseLower (L.H s).coarseUpper ∧
      HEq D (L.row r) ∧ (Centered.Physical I (s+1) D.level D.level D.raw ∧ Centered.Exterior Z D.level D.raw) ∧ FitV8.FullLimits X (thinHistory D.data.history hg) ∧
      QualitativePolynomialRates X (L.G s) ∧
      X.originalSeams = ∅ ∧ SmallPosition X ∧ SmallNormals X ∧
      (∃ (R : ℝ) (W : ℕ → E (n+1) ≃ₜ E (n+1)) (a : ℕ → ℝ), Tendsto a atTop (𝓝 0) ∧
        ∀ j, 0 < a j ∧ a j ≤ 1 ∧ uniformStep X R j (W j) (a j)) ∧
      (∃ R : ℝ, ∀ j, ∃ W : E (n+1) ≃ₜ E (n+1), EqOn W id (Metric.ball 0 R)ᶜ ∧
        EqOn W (X.globalHomeomorphism j) (closure (Ω : Set (E (n+1)))) ∧
        EqOn W.symm (X.globalHomeomorphism j).symm (closure ((F.stage j).trial.D : Set (E (n+1)))) ∧
        W '' (Ω : Set (E (n+1))) = ((F.stage j).trial.D : Set (E (n+1))) ∧
        LipschitzWith 2 W ∧ LipschitzWith 2 W.symm ∧
        (∀ x, dist (W x) x ≤ (F.stage j).maximum) ∧
        (∀ x y, dist (W x-x) (W y-y) ≤ dist x y)) ∧
      (3 ≤ n+1 → FixedInputGrowth F (X.fixedInput u) ∧
        ∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = X.fixedInput u)
theorem uniform {Z : Centered.Roots I} (h : Complete hd I Z) : Uniform hd I Z := by
  obtain ⟨B,h₀,h₁,h₂,h⟩ := h
  refine ⟨B,h₀,h₁,h₂,?_⟩
  intro q hq ell he
  obtain ⟨L,T,ht,h⟩ := h q hq ell he
  refine ⟨L,T,ht,?_⟩
  intro ε hp
  obtain ⟨u,hu,h⟩ := h ε hp
  refine ⟨u,hu,?_⟩
  intro s Λ ν hΛ hν
  obtain ⟨r,t,D,m,hg,hf,hr,hc,hl,hq',hs,hx,hn,hb,hg'⟩ := h s Λ ν hΛ hν
  exact ⟨r,t,D,m,hg,hf,hr,hc,hl,hq',hs,hx,hn,single_sequence _ hx hb,hb,hg'⟩

end RitzPk.FitV9.Tangent
end
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

open PolynomialHistory
variable {n m : ℕ} {D O' : TopologicalSpace.Opens (E (n+1))}
  {M : BoundaryFittedMesh O'} {L : Layer D O' M m} {A : Batch D L.G}

open P18 GaugeLevel Presentation Steps
open PolynomialHistory PolynomialHistory.NodalImage PolynomialHistory.V09
variable {q N : ℕ}

open RitzPk.FitV9.Closed
namespace Route

open AffineExpressions Completion.HighDim.SourceRelative
variable {P : BoundaryPresentation Ω q} {B : Data Ω q N}

attribute [local instance] ord
open Geometry.Staircase

open Refinement
variable {P₀ : BoundaryPresentation D q} {f : E (n+1) → E (n+1)}

set_option maxHeartbeats 4000000 in
theorem c1_uniform (hd : 2 ≤ n+1) (hb : Bornology.IsBounded (D : Set (E (n+1))))
    (hn : (D : Set (E (n+1))).Nonempty)
    (h : HasOneSidedRegularBoundary (D : Set (E (n+1))) 1) :
    ∃ (N : ℕ) (B₀ : Data D 1 N) (I : B₀.Joins 1)
      (Z : B₀.Flattening) (R₁ : ResolvedDomain Z.D Z.tests) (T : ResolvedDomain.FacetTable R₁.mesh)
      (W : (Z.presentation R₁ T).MixedJoins 1),
      W.selected = B₀.β '' carrier I.pieces ∧ W.selected = ∅ ∧
    ∃ X : Base D, ∀ ε : ℝ, 0 < ε →
      ∃ (Y : (projected X B₀).Flattening) (R : ResolvedDomain Y.D Y.tests)
        (J : Weld X B₀ Y) (H : AffineHierarchy Y.D R.mesh),
        (∀ x, ‖Y.F.symm x - x‖ ≤ ε) ∧
        (∀ x y, dist (Y.F.symm x-x) (Y.F.symm y-y) ≤ ε * dist x y) ∧
        ∀ᶠ m in atTop, Protected (H.mesh m) ∧
        ∃ L : Layer D Y.D (H.mesh m) m,
          L.r = depth X ∧ L.chart = J.prismMap (actual X) ∧
          ∃ (A : Batch D L.G) (S : L.Start A)
            (_b : BoundaryTraceRefinement (Z.presentation R₁ T) A.fixed),
            (∀ i, ∀ x ∈ (A.fixed.mesh.T i).refCell, ContDiffAt ℝ 1 (A.fixed.mesh.T i).forward x) ∧
            S.Insertions ∧ Foot.Projected S ∧ Foot.AllNodes S ∧
            (∀ {K : ℝ≥0} (U : Height X K), Lifted S U (move J.T U) (J.prismMap U)) ∧
            FitV9.Tangent.Uniform hd S.I S.roots := by

  obtain ⟨N,B₀,I,Z,R₁,T,W,hw,he,X,hX⟩ := c1 hd hb hn h
  refine ⟨N,B₀,I,Z,R₁,T,W,hw,he,X,?_⟩
  intro ε hε
  obtain ⟨Y,R,J,H,h₁,h₂,hm⟩ := hX ε hε
  refine ⟨Y,R,J,H,h₁,h₂,?_⟩
  filter_upwards [hm] with m h
  obtain ⟨hp,L,hr,hc,A,S,b,hf,hi,hp',hn',hl,ht⟩ := h
  exact ⟨hp,L,hr,hc,A,S,b,hf,hi,hp',hn',hl,FitV9.Tangent.uniform ht⟩

end Route
end RitzPk.FitV9.Tube.Fold
end
