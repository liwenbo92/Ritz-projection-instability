import RitzPk.OrdersV9Choice
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled
open RitzMain.Analysis.Sobolev Geometry.PersistentReference
open RitzPk.FitV9 RitzMain.Analysis.ScaleSelection
open Inputs Set Filter MeasureTheory
open scoped Classical Topology

variable {n : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
    {ell : ℝ}

open RitzPk.Presentation Refinement FitV9.Linked
variable {N : ℕ} {A₀ : Data Ω 1 N} {P : BoundaryPresentation Ω 1}

def Joint (hd3 : 3 ≤ n+1)
    (h : FitV9.Orders.Smooth A₀) (F₀ : Refinement A₀ P) (W₀ : P.MixedJoins 1)
    (R : SmoothAffineCoreRealization Ω) (I : Grid.InitialReservoir (underlying R))
    (Z₀ : Centered.Roots I) (ell : ℝ) : Prop :=
    let hd : 2 ≤ n+1 := by omega
    ∃ (B : TopologicalSpace.Opens (E (n+1))) (hB : Ω ≤ B)
      (D : ∀ s : ℕ, JointChoice R I (s+1) hd B ell)
      (T : ℕ → Plan (n+1)),
      Tube.Fold.History (underlying R) Z₀.order ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧ I.support ⊆ interior R.core ∧
      (∀ s p, ((D s).moving p).P = FitV9.Orders.raised h F₀ (p+1) ∧
         ((D s).moving p).joins.selected = W₀.selected) ∧ (∀ p, Full Ω (p+1) (T p)) ∧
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
                         (∀ j i, Tiled (Z.mesh j) (Z.globalHomeomorphism j '' physFace M.P i)) ∧
                         (Centered.Physical I (s+1) Y.persistent.coarseLevel Y.persistent.boundaryLevel Y.raw ∧
                           Centered.Exterior Z₀ Y.persistent.boundaryLevel Y.raw) ∧
                         LocalRow Y R.core ∧ FitV8.FullLimits Z (thinHistory Y.history hg) ∧
                         Nonempty (SharpPolynomialRates Z M.G) ∧
                         FixedInputGrowth F (H01_inclusion hB U.u) ∧
                         (∀ j, H01_inclusion (F.inner j) ((Z.transport j).map U.u) = H01_inclusion hB U.u) ∧
                         (∀ j, M.H.minimumPrefactor * retainedHistoryFloor Y.persistent.boundaryScale
                           Y.persistent.coarseScale M.H.rho (2*j+m) ≤ (F.stage j).minimum) ∧
                         ∀ j, FitV8.TargetNormals M.joins Z M.G j ∧ FitV8.CompactStage Z b W j

set_option maxHeartbeats 3600000 in
theorem joint (hd3 : 3 ≤ n+1) (hΩ : Bornology.IsBounded (Ω : Set (E (n+1))))
    (h : FitV9.Orders.Smooth A₀) (F₀ : Refinement A₀ P) (W₀ : P.MixedJoins 1)
    (R : SmoothAffineCoreRealization Ω) (I : Grid.InitialReservoir (underlying R))
    (Z₀ : Centered.Roots I) (hi : I.support ⊆ interior R.core)
    (ha : R.mesh.WholeMapAffine (I.subdivision.parent I.cell))
    (b₀ : BoundaryTraceRefinement P (underlying R)) (hell : 0 < ell) :
    Joint hd3 h F₀ W₀ R I Z₀ ell := by
  unfold Joint
  intro hd
  obtain ⟨B,hB,hb,hbuf⟩ := NodalImage.buffer_exists hΩ
  choose D hl using fun s : ℕ => prism_order_data hd R I (hi.trans interior_subset)
    ha h F₀ b₀ W₀ hB hb hbuf (k := s+1) (by omega) hell
  choose T hT hbook using book D
  refine ⟨B,hB,D,T,Tube.Fold.history (by omega) Z₀.order,hb,hi,fun s p => ⟨(hl s p).1,(hl s p).2.1⟩,hT,?_⟩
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
    ?_,Y.recorded.full Z₀,(hl s p).2.2 _ t,FitV8.limits _ hb _,⟨thinRates Y.sharp hg⟩,thin_growth hg _ (hK m hm),
    fun j => transported_common hB U hU Y.motion Y.sharp (2*j+m),
    fun j => Y.persistent.fullHistoryMinimum (2*j+m),fun j => hN (2*j+m) (by omega)⟩
  swap
  · intro j i
    let l := 2*j+m
    change Tiled (Y.motion.mesh l) (Y.motion.globalHomeomorphism l '' physFace M.P i)
    rw [Y.same_map]
    have he : (Y.stages l).domain = (Y.family.stage l).trial.D := by
      apply SetLike.ext'
      rw [← Y.motion.domainImage,Y.same_map]
      rfl
    exact Tiled.move (stage_tiled (atOrder R M.trace) (Y.raw l) (Y.stages l) i) he (Y.actual l)
  intro j
  refine ⟨hbook p s t (2*j+m),?_⟩
  have hdiam := Y.persistent.actualMaximum (2*j+m)
  rw [Y.persistent.coarse_eq,M.unit _ _,one_mul,Y.coarse,← dyadic_eq_rpow_neg] at hdiam
  exact hdiam
end RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled

end
