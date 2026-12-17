import RitzPk.FitV8Core
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8
open RitzMain.Analysis.Sobolev Completion Completion.Public
open Completion.Public.PolynomialHistory Set Filter
open Completion.Public.PolynomialHistory.Twin Completion.Inputs
open scoped Topology

variable {n q : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

theorem core_catalogue (hd : 2 ≤ n+1) (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (hne : (Ω : Set (E (n+1))).Nonempty) :
    ∃ Y : ProjectedCatalogue hd P, Y.I.support ⊆ interior Y.T.core := by
  obtain ⟨T,reg,⟨tr⟩⟩ := projected_reconstruction hd hq P hne
  obtain ⟨I,hI⟩ := RegularLocalization.initial_inside (by omega) T.realization T.coreInterior T.coreInside
  obtain ⟨G⟩ := degreeBanks_exists hd I
  refine ⟨⟨T,fun i => Classical.choice (reg i),tr,I,hI.trans interior_subset,T.coreAffine _ ?_,G⟩,hI⟩
  obtain ⟨x,hx⟩ := I.subdivision.mesh.interiorsNonempty I.cell
  have hx' : x ∈ I.support := interior_subset hx
  exact ⟨x,I.subdivision.physical_subset I.cell hx',interior_subset (hI hx')⟩

def SharpMotion (hd : 2 ≤ n+1) (P : BoundaryPresentation Ω q) (J : P.MixedJoins q) : Prop :=
  ∃ (Y : ProjectedCatalogue hd P) (L : UniversalReferenceClock Y.T.realization q)
      (B : TopologicalSpace.Opens (E (n+1))),
    Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    Y.I.support ⊆ interior Y.T.core ∧ IsCompact Y.I.support ∧ Y.I.support ⊆ (Ω : Set (E (n+1))) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
      (H : PersistentHistoryConstants (n+1) k) (b M : ℝ), 0 < M ∧ C.support = Y.I.support ∧
      ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν →
        ∃ (F : StrongFamily B k hd .nonnegative C ell Λ ν)
          (X : PolynomialHistory.Reading Y.T.realization J.selected q G H F),
          Nonempty (PersistentUniversalClock X.persistent (X.original.symm ▸ L)) ∧
          (∀ j, Y.I.support ⊆ ((F.stage j).trial.D : Set (E (n+1)))) ∧ FullLimits X.motion X.history ∧
          (∀ j, EqOn (X.motion.globalHomeomorphism j) id Y.T.core) ∧
          ∃ (m : ℕ) (hg : ThinGrade F Λ ν m),
            let V := thinExtras X.motion hg
            FullLimits V (thinHistory X.history hg) ∧ Nonempty (SharpPolynomialRates V G) ∧
            (∀ j, CompactStage V b M j ∧ TargetNormals J V G j) ∧
            (∀ j, tsupport ((thinFamily F hg).source j : E (n+1) → ℝ) ⊆ X.host (2*j+m)) ∧
            Pairwise (fun i j => Disjoint (X.host (2*i+m)) (X.host (2*j+m))) ∧
            ∀ p : ℝ, Tendsto (fun j =>
              (((thinFamily F hg).stage j).output hd ((thinFamily F hg).source j)).toReal /
                (logScale ell ((thinFamily F hg).stage j).minimum)^p) atTop atTop

set_option maxHeartbeats 2400000 in
theorem sharpMotion (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (P : BoundaryPresentation Ω q) (hP : P.HolderBelowOne) (J : P.MixedJoins q)
    (hne : (Ω : Set (E (n+1))).Nonempty) : SharpMotion hd P J := by
  obtain ⟨B,hB,hb,hbuf⟩ := NodalImage.buffer_exists P.realization.mesh.bounded
  obtain ⟨Y,hY⟩ := core_catalogue hd hq P hne
  obtain ⟨L⟩ := universalPolynomialClock_exists q hq _ (Y.subpower hP) 1 zero_lt_one
  let K : UniversalReferenceClock Y.T.realization q :=
    ⟨1,zero_lt_one,Y.regular,Y.subpower hP,L⟩
  refine ⟨Y,K,B,hB,hb,hY,Y.I.support_compact,Y.I.support_inside,?_⟩
  intro k hk
  have hs := core_keep_supply hd hq J Y hB hb hbuf hk
  rw [single_dilation] at hs
  obtain ⟨Z,hZ⟩ := hs
  obtain ⟨b,M,hM,hcomp⟩ := compact_sharp hq P.realization.mesh.bounded hd Z.G
  refine ⟨Z.C,Z.G,Z.H,b,M,hM,hZ,?_⟩
  intro ell Λ ν hell hΛ hν
  obtain ⟨F,X,hX,hfix⟩ := Z.universal K rfl hell hΛ hν
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((hcomp X.motion X.sharp).and
    (nearest_component hq J X.motion X.selected X.sharp))
  have hg : ThinGrade F Λ ν m := fun j _ => X.grading _
  exact ⟨F,X,hX,fun j => hZ ▸ F.supportInside j,limits X.motion hb X.history,hfix,
    m,hg,limits _ hb _,⟨thinRates X.sharp hg⟩,fun j => hm (2*j+m) (by omega),
    fun j => X.support _,fun _ _ h => X.separated.disjoint (by omega),allLogs _⟩

end RitzPk.FitV8
