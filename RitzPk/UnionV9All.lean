import RitzPk.UnionV9Orders
import RitzPk.FitV8Orders
import RitzPk.UnionV9Boundary
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled
open RitzMain.Analysis.Sobolev Geometry.PersistentReference
open RitzPk.FitV9 RitzMain.Analysis.ScaleSelection
open Inputs Set Filter MeasureTheory
open scoped Classical Topology

variable {n : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
    {R : SmoothAffineCoreRealization Ω} {I : Grid.InitialReservoir (underlying R)}
    {hd : 2 ≤ n+1} {ε ell : ℝ}
    (D : ∀ s : ℕ, JointChoice R I (s+1) hd B ell) (hB : Ω ≤ B)

theorem book (p : ℕ) :
    ∃ T : Plan (n+1), Full Ω (p+1) T ∧ ∀ s t j : ℕ,
      let X := ((D s).moving p).get (slot s p t) t
      T (X.level j) = some ⟨(X.family.stage j).trial.D,X.motion.mesh j⟩ := by
  let Y (r : ℕ) := ((D (Nat.unpair r).1).moving p).get r (Nat.unpair (Nat.unpair r).2).2
  obtain ⟨T,hT,_⟩ := schedule (n := n) (fun i => (Y i).level) (fun i => (Y i).address_eq)
    (fun i j => ⟨((Y i).family.stage j).trial.D,(Y i).motion.mesh j⟩)
  let x := Y 0
  let H := ((D (Nat.unpair 0).1).moving p).H
  obtain ⟨m,hg⟩ := (thin_grade_eventually x.motion (demand_pos _) le_rfl (slope_gt_one _) le_rfl).exists
  have hf : Follows T (thinExtras x.motion hg) (fun j => x.level (2*j+m)) H.coarseLower H.coarseUpper := by
    refine ⟨increasing x.address_eq m,H.coarseLower_pos,H.coarseUpper_pos,?_⟩
    intro j
    refine ⟨hT 0 (2*j+m),?_⟩
    have h := x.persistent.actualMaximum (2*j+m)
    have hu : x.persistent.scaleUnit = 1 := ((D _).moving p).unit 0 _
    rw [x.persistent.coarse_eq,hu,one_mul,x.coarse,← dyadic_eq_rpow_neg] at h
    exact h
  obtain ⟨U,hU,hp,_⟩ := totalize x.address_eq hf
  refine ⟨U,hU,?_⟩
  intro i t j
  refine hp _ _ ?_ (good _ _)
  have he := hT (slot i p t) j
  dsimp only [Y,slot] at he
  have hx := Nat.unpair_pair i (Nat.pair p t)
  generalize Nat.unpair (Nat.pair i (Nat.pair p t)) = a at hx he
  subst a
  have hy := Nat.unpair_pair p t
  dsimp only at he
  generalize Nat.unpair (Nat.pair p t) = b at hy he
  subst b
  exact he

set_option maxHeartbeats 2800000 in
theorem joint_orders (hd3 : 3 ≤ n+1) (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty)
    (h : (Nonempty (BoundaryFittedMesh Ω) ∧ HasOneSidedLipschitzBoundary (Ω : Set (E (n+1)))) ∨
      OneSidedSmoothBoundary Ω) (hell : 0 < ell) :
    let hd : 2 ≤ n+1 := by omega
    ∃ (R : SmoothAffineCoreRealization Ω) (I : Grid.InitialReservoir (underlying R))
      (B : TopologicalSpace.Opens (E (n+1))) (hB : Ω ≤ B)
      (D : ∀ s : ℕ, JointChoice R I (s+1) hd B ell)
      (T : ℕ → Plan (n+1)),
      Bornology.IsBounded (B : Set (E (n+1))) ∧ I.support ⊆ interior R.core ∧
      (∀ p, Full Ω (p+1) (T p)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ U : CommonInput Ω ε,
        ‖H01_gradient Ω U.u‖ < ε ∧ tsupport U.value ⊆ I.support ∧
        ∀ s p : ℕ, let A := D s
                   let M := A.moving p
                   ∃ b W : ℝ, 0 < W ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
                     ∃ t m : ℕ, let Y := M.get (slot s p t) t
                       ∃ hg : ThinGrade Y.family Λ ν m,
                         let F := thinFamily Y.family hg
                         let Z := thinExtras Y.motion hg
                         Follows (T p) Z (fun j => Y.level (2*j+m)) M.H.coarseLower M.H.coarseUpper ∧
                         LocalRow Y R.core ∧ FitV8.FullLimits Z (thinHistory Y.history hg) ∧
                         Nonempty (SharpPolynomialRates Z M.G) ∧
                         FixedInputGrowth F (H01_inclusion hB U.u) ∧
                         (∀ j, H01_inclusion (F.inner j) ((Z.transport j).map U.u) = H01_inclusion hB U.u) ∧
                         (∀ j, M.H.minimumPrefactor * retainedHistoryFloor Y.persistent.boundaryScale
                           Y.persistent.coarseScale M.H.rho (2*j+m) ≤ (F.stage j).minimum) ∧
                         ∀ j, FitV8.TargetNormals M.joins Z M.G j ∧ FitV8.CompactStage Z b W j := by
  intro hd
  have hR : ∃ R : SmoothAffineCoreRealization Ω, SmoothTraces R := by
    rcases h with ⟨⟨M⟩,hL⟩ | hreg
    · obtain ⟨R,_,_,_,ht⟩ := affine_geometry hd M hne hL
      exact ⟨R,ht⟩
    · obtain ⟨R,_,_,_,ht⟩ := smooth_geometry hd hΩ hne hreg
      exact ⟨R,ht⟩
  obtain ⟨R,ht⟩ := hR
  obtain ⟨I,hi,ha⟩ := inner_order hd R
  obtain ⟨B,hB,hb,hbuf⟩ := NodalImage.buffer_exists hΩ
  choose D hl using fun s : ℕ => fixed_order_data hd R I (hi.trans interior_subset)
    ha ht hB hb hbuf (k := s+1) (by omega) hell
  choose T hT hbook using book D
  refine ⟨R,I,B,hB,D,T,hb,hi,hT,?_⟩
  intro ε hε
  let V := (gather D hB).datum hd3 hε
  have hv : ‖H01_gradient Ω V.u‖ < ε := by linarith [V.energy]
  let U : CommonInput Ω ε := { V with energy := hv.le }
  have hu : tsupport U.value ⊆ I.support := (gather D hB).datum_support hd3 hε
  refine ⟨U,hv,hu,?_⟩
  intro s p A M
  obtain ⟨b,W,hW,hc⟩ := FitV8.compact_sharp (q := p+1) (by omega) hΩ hd M.G
  refine ⟨b,W,hW,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨t,h₁,h₂⟩ := cofinal (Λ := Λ) hν
  let Y := M.get (slot s p t) t
  have hwin : ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
      ThinSignal Y.family (H01_inclusion hB U.u) m :=
    wins D hB hd3 hε s p t
  obtain ⟨K,hK⟩ := hwin
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((FitV8.nearest_component (by omega)
    M.joins Y.motion Y.selected Y.sharp).and (hc Y.motion Y.sharp))
  obtain ⟨m,hg,hm,hn⟩ := ((thin_grade_eventually Y.motion hΛ h₁ (slope_gt_one _) h₂).and
    ((eventually_ge_atTop K).and (eventually_ge_atTop N))).exists
  have hU : tsupport U.value ⊆ A.C.support := hu.trans A.support.symm.subset
  refine ⟨t,m,hg,⟨increasing Y.address_eq m,M.H.coarseLower_pos,M.H.coarseUpper_pos,?_⟩,
    hl s p _ t,FitV8.limits _ hb _,⟨thinRates Y.sharp hg⟩,thin_growth hg _ (hK m hm),
    fun j => transported_common hB U hU Y.motion Y.sharp (2*j+m),
    fun j => Y.persistent.fullHistoryMinimum (2*j+m),fun j => hN (2*j+m) (by omega)⟩
  intro j
  refine ⟨hbook p s t (2*j+m),?_⟩
  have hdiam := Y.persistent.actualMaximum (2*j+m)
  rw [Y.persistent.coarse_eq,M.unit _ _,one_mul,Y.coarse,← dyadic_eq_rpow_neg] at hdiam
  exact hdiam
end RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled
