import RitzPk.Completion.Core.PersistentFixedClock
import RitzPk.Completion.Geometry.Approximation

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter
open scoped Topology ENNReal Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The selected clock and actual history stay available to the original
public wrapper. Stage equality ties every extra property to this family. -/
structure Selected (R : FixedRealization Ω) (k : ℕ) (C : Constants Ω)
    (start : ℕ) (hd : 2≤d) (ell Λ ν : ℝ) where
  clock : Clock C Λ ν start
  history : History R k C clock.level
  family : StrongFamily Ω k hd .nonnegative C.structural ell Λ ν
  stage_eq : ∀J,family.stage J=PhysicalStage.mapped Ω (history.mesh J)

/-- A genuine actual history gives every quantitative StrongFamily field.
Neither density nor an abstract Ritz-growth assumption is used here. -/
theorem History.strongFamily {R : FixedRealization Ω} {C : Constants Ω}
    {Λ ν : ℝ} {start : ℕ} (W : Clock C Λ ν start)
    (H : History R k C W.level) (hd : 2≤d) (ell : ℝ)
    (hell : 0<ell) (hΛ : 0<Λ) (hν : 1<ν) :
    ∃F : StrongFamily Ω k hd .nonnegative C.structural ell Λ ν,
      ∀J,F.stage J=PhysicalStage.mapped Ω (H.mesh J) := by
  obtain ⟨L,hL,hstage,hfine⟩ := W.mesh_finish H ell hell hΛ hν
  have hlog : ∀J,1≤J →
      logScale ell (H.mesh J).minDiameter≤L*(1+(J:ℝ)) :=
    fun J hJ=>(hstage J hJ).2.2
  let F : StrongFamily Ω k hd .nonnegative C.structural ell Λ ν := {
    stage J := .mapped Ω (H.mesh J)
    inner _ := le_refl Ω
    source J := (H.certificate J).input
    sourceSupport J := (H.certificate J).support
    supportInside _ := C.inside
    sourceSign _ J := H.positive J
    sourceUnit J := (H.certificate J).unit
    shape J := H.shape J
    minimumPos J hJ := (hstage J hJ).1
    grading J hJ := (hstage J hJ).2.1
    maximumTendsToZero := hfine
    logConstant := L
    logConstant_pos := hL
    linearLog := hlog
    growth J _ := H.output_growth hd J
    energy hd3 J _ := W.energy_decay H hd3 J
    allLogPowers := by
      intro p hp
      have h := same_sequence_polylog (γ:=C.structural.growth)
        (c:=C.structural.signal) (B:=L)
        (hMin:=fun J=>(H.mesh J).minDiameter/ell)
        (inputNorm:=fun _=>1)
        (outputNorm:=fun J=>((H.certificate J).output hd).toReal)
        C.structural.growth_gt_one C.structural.signal_pos hL
        (fun _ _=>rfl) hlog (fun J _=>H.output_growth hd J) p hp
      simpa only [logScale,mul_one] using! h.1 }
  exact ⟨F,fun _=>rfl⟩

/-- Quantitative selection after a concrete, grading-independent history
producer has been supplied. This theorem does not produce that geometry.
Its three schedule conditions are arithmetic inputs to the producer. -/
theorem select {R : FixedRealization Ω} (C : Constants Ω) (start : ℕ)
    (produce : ∀ level : ℕ→ℕ, StrictMono level →
      (∀J,start≤level J) → (∀J,1≤level J) → Nonempty (History R k C level))
    (hd : 2≤d) (ell Λ ν : ℝ) (hell : 0<ell) (hΛ : 0<Λ) (hν : 1<ν) :
    Nonempty (Selected R k C start hd ell Λ ν) := by
  obtain ⟨W⟩ := clock_exists C Λ ν hΛ hν start
  obtain ⟨H⟩ := produce W.level W.strictly_increasing W.level_ready W.level_positive
  obtain ⟨F,hF⟩ := History.strongFamily W H hd ell hell hΛ hν
  exact ⟨⟨W,H,F,hF⟩⟩

/-- The identity inclusion at an exact domain does not alter its full
trial submodule. The arbitrary proof of domain inclusion is irrelevant. -/
theorem ambientSpace_eq_of_mapped {T : PhysicalStage d k}
    (h : T.trial.D≤Ω) (M : MappedMesh Ω)
    (he : T=PhysicalStage.mapped Ω M) : T.ambientSpace Ω h=(M.pkStage k).V := by
  subst T
  change extendedTrial Ω Ω h (M.pkStage k).V=(M.pkStage k).V
  ext u
  constructor
  · rintro ⟨v,hv,he⟩
    change H01_inclusion h v=u at he
    have hid : H01_inclusion h v=v := by
      apply Subtype.ext
      rfl
    rw [hid] at he
    exact he ▸ hv
  · intro hu
    exact ⟨u,hu,by apply Subtype.ext; rfl⟩

namespace Selected
variable {R : FixedRealization Ω} {C : Constants Ω} {start : ℕ}
  {hd : 2≤d} {ell Λ ν : ℝ} (S : Selected R k C start hd ell Λ ν)

theorem exactDomain : S.family.Exact := by
  intro J
  simp only [S.stage_eq J,PhysicalStage.trial_domain,PhysicalStage.domain]

theorem compatible : S.family.Compatible := by
  intro J
  rw [S.stage_eq J]
  exact ⟨(S.history.unchanged J).faceToFace,
    (S.history.unchanged J).compatible,(S.history.unchanged J).boundaryFitted⟩

/-- At the same exact domain, zero extension is literally the identity.
This is an equality of the full ambient space, not an approximation claim. -/
theorem ambientSpace_eq (J : ℕ) :
    (S.family.stage J).ambientSpace Ω (S.family.inner J)=
      ((S.history.mesh J).pkStage k).V :=
  ambientSpace_eq_of_mapped (S.family.inner J) (S.history.mesh J) (S.stage_eq J)

theorem literalSpaceNested : S.family.LiteralSpaceNested := by
  intro i j hij
  dsimp only
  rw [S.ambientSpace_eq i,S.ambientSpace_eq j]
  exact S.history.fullSpace_monotone k hij

/-- This bridge accepts all-later approximants only in the actual returned
full spaces. No canonical-grid inclusion, density, or interpolation is
inferred merely from a shape bound and a vanishing diameter. -/
theorem approximation_of_allLater
    (happrox : ∀u : H01 Ω,∀ε : ℝ,0<ε → ∀ᶠJ in atTop,
      ∃v : ((S.history.mesh J).pkStage k).V,‖u-(show H01 Ω from v.val)‖<ε) :
    S.family.H01Approximation := by
  intro u ε hε
  filter_upwards [happrox u ε hε] with J hJ
  obtain ⟨v,hv⟩ := hJ
  refine ⟨⟨v.val,?_⟩,hv⟩
  rw [S.ambientSpace_eq J]
  exact v.property

/-- Exact same-family convergence follows from the actual approximation
producer and boundedness of the original finite realization. -/
theorem convergence_of_allLater
    (happrox : ∀u : H01 Ω,∀ε : ℝ,0<ε → ∀ᶠJ in atTop,
      ∃v : ((S.history.mesh J).pkStage k).V,‖u-(show H01 Ω from v.val)‖<ε) :
    S.family.H01Approximation ∧ S.family.GradientConverges ∧ S.family.H01Converges := by
  have ha := S.approximation_of_allLater happrox
  exact ⟨ha,Geometry.gradientConverges_of_H01Approximation S.family ha,
    Geometry.H01Converges_of_H01Approximation S.family R.mesh.bounded ha⟩

end Selected

end RitzPk.Completion.PersistentFixed
