import RitzPk.Completion.Core.ExactHeightSchedule
import RitzPk.Completion.Core.ExactClearanceFamilies

/-!
# A graded interior insertion on a possibly sparse sequence of affine domains

The mesh level can repeat. The canonical input has the original index J
even at a repeated level. Constants, reservoir and outer trace are fixed
before the grading request. Every boundary contact, including a single
vertex, is tested on the actual completed mesh.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzPk.Completion.Geometry RitzPk.Completion.Public
open Set Metric Filter MeasureTheory
open scoped Topology Classical ENNReal Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {Q : MovingGrid Ω}

structure MovingChoice (P : MovingSupply Q k) (ell Λ ν : ℝ) where
  index : ℕ → ℕ
  mono : Monotone index
  cofinal : Tendsto index atTop atTop
  strict : (∀ t, Q.level 0 ≤ t → ∃ i, Q.level i = t) → StrictMono index
  ready : ∀ J, P.start ≤ index J
  budget : ∀ J, Q.scale (index J)*P.B^J ≤ (1/4:ℝ)^J
  L : ℝ
  L_pos : 0 < L
  estimates : ∀ J, 1 ≤ J →
    let M := (P.complete _ (ready J) J).mesh
    0 < M.minDiameter ∧ Λ*M.maxDiameter^ν ≤ M.minDiameter ∧
      logScale ell M.minDiameter ≤ L*(1+(J:ℝ))
  shrinks : Tendsto (fun J => (P.complete _ (ready J) J).mesh.maxDiameter) atTop (𝓝 0)

theorem MovingSupply.choose_levels (P : MovingSupply Q k) (N : ℕ)
    (hw : ∀ t, Q.level 0 ≤ t → ∃ i, t ≤ Q.level i ∧ Q.level i ≤ 2*t+N)
    {ell Λ ν : ℝ} (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) :
    Nonempty (MovingChoice P ell Λ ν) := by
  obtain ⟨j,L,hL,hm,ht,hs,he,hfinish⟩ :=
    height_window_schedule_with_dense Q.level Q.increasing N hw (Q.level P.start)
      P.a_pos P.b_pos P.rho_pos P.rho_lt_one P.B_nonneg hΛ hν hell
  have hr (J : ℕ) : P.start ≤ j J := Q.increasing.le_iff_le.mp (he J).1
  let M := fun J => (P.complete _ (hr J) J).mesh
  obtain ⟨hb,hl⟩ := hfinish (fun J => (M J).minDiameter) (fun J => (M J).maxDiameter)
    (fun J _ => P.minmax _ (hr J) J)
  exact ⟨⟨j,hm,ht,hs,hr,fun J => (he J).2,L,hL,hb,hl⟩⟩

namespace MovingChoice
variable {P : MovingSupply Q k} {ell Λ ν : ℝ} (A : MovingChoice P ell Λ ν)

def stageData (J : ℕ) := P.complete _ (A.ready J) J

theorem output (hd : 2 ≤ d) (J : ℕ) :
    P.c/P.reaction * P.gamma^J ≤ ((A.stageData J).certificate.output hd).toReal := by
  have h := ((A.stageData J).certificate.output_bound hd P.reaction_pos).2
  convert h using 1
  ring

theorem energy (hd3 : 3 ≤ d) (J : ℕ) :
    ‖H01_gradient (Q.domain (A.index J))
      (H01_test _ (A.stageData J).certificate.input)‖ ≤ P.energy*(1/2:ℝ)^J := by
  apply energy_norm_finish _ P.energy (norm_nonneg _) P.energy_nonneg J
  exact (P.sourceEnergy hd3 _ (A.ready J) J).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.budget J) (sq_nonneg P.energy))

def family (hd : 2 ≤ d) : StrongFamily Ω k hd .nonnegative P.constants ell Λ ν where
  stage := fun J => .affine (Q.domain (A.index J)) (Q.domain_bounded _) (A.stageData J).mesh
  inner := fun J => subset_closure.trans (Q.inside _)
  source := fun J => (A.stageData J).certificate.input
  sourceSupport := fun J => (A.stageData J).certificate.support
  supportInside := fun J => (A.stageData J).K_interior
  sourceSign := fun _ J => (A.stageData J).certificate.nonnegative
  sourceUnit := fun J => (A.stageData J).certificate.unit
  shape := fun J => (A.stageData J).shape
  minimumPos := fun J hJ => (A.estimates J hJ).1
  grading := fun J hJ => (A.estimates J hJ).2.1
  maximumTendsToZero := A.shrinks
  logConstant := A.L
  logConstant_pos := A.L_pos
  linearLog := fun J hJ => (A.estimates J hJ).2.2
  growth := fun J _ => A.output hd J
  energy := fun hd3 J _ => A.energy hd3 J
  allLogPowers := by
    intro p hp
    have h := same_sequence_polylog (γ := P.gamma)
      (c := P.c/P.reaction) (B := A.L)
      (hMin := fun J => (A.stageData J).mesh.minDiameter/ell)
      (inputNorm := fun _ => 1)
      (outputNorm := fun J => ((A.stageData J).certificate.output hd).toReal)
      P.gamma_gt_one (div_pos P.c_pos P.reaction_pos) A.L_pos
      (fun _ _ => rfl) (fun J hJ => (A.estimates J hJ).2.2)
      (fun J _ => A.output hd J) p hp
    simpa only [logScale, mul_one] using! h.1

theorem inner (hd : 2 ≤ d) (hk : 1 ≤ k) :
    InnerExtras k hd P.constants ell Λ ν (A.family hd) := by
  have ha : (A.family hd).Affine := fun _ => trivial
  have hx : ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
      ∀ᶠ J in atTop, K ⊆ (((A.family hd).stage J).trial.D : Set (E d)) :=
    fun K hc hi => A.cofinal.eventually (Q.exhausts K hc hi)
  have happ := inner_affine_family_approximation Ω k hk hd .nonnegative P.constants
    ell Λ ν (A.family hd) ha hx
  exact {
    affine := ha
    compactStage := fun J => (Q.domain_bounded (A.index J)).isCompact_closure
    strictInner := fun J => Q.inside (A.index J)
    domainNested := fun _ _ h => Q.domain_mono (A.mono h)
    exhausts := hx
    approximation := happ
    gradientConvergence := gradientConverges_of_H01Approximation _ happ }

theorem size (J : ℕ) :
    Q.a*Q.scale (A.index J) ≤ (A.stageData J).mesh.maxDiameter ∧
    (A.stageData J).mesh.maxDiameter ≤ Q.b*Q.scale (A.index J) := by
  have h := (P.minmax _ (A.ready J) J).2.2
  rw [P.b_eq] at h
  exact ⟨P.completed_maximum_lower _ (A.ready J) J,h⟩

end MovingChoice

/-- The same canonical seed construction as G13, now for a moving grid. -/
theorem Geometry.MovingGrid.supply (Q : MovingGrid Ω) (hd : 2 ≤ d) (hk : 1 ≤ k)
    (S : EnclosedSeed d k) : Nonempty (MovingSupply Q k) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+1 := ⟨d-1,by omega⟩
  have hp : 0 < k := by omega
  obtain ⟨I⟩ := S.canonicalInputs hp hd
  exact S.canonical_moving_supply hp I hd Ω Q

end RitzPk.Completion
