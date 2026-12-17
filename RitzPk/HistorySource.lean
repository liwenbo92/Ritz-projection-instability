import RitzPk.UnchangedRow

/-! Retain both the physical stage identity and the actual pointwise
witness chosen by the supplied fixed-map history. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter
open scoped Topology ENNReal Distributions
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem History.withSource {R : FixedRealization Ω} {C : Constants Ω}
    {Λ ν : ℝ} {start : ℕ} (W : Clock C Λ ν start)
    (H : History R k C W.level) (hd : 2≤d) (ell : ℝ)
    (hell : 0<ell) (hΛ : 0<Λ) (hν : 1<ν) :
    ∃F : StrongFamily Ω k hd .nonnegative C.structural ell Λ ν,
      (∀J,F.stage J = PhysicalStage.mapped Ω (H.mesh J)) ∧
      ∀ j, (F.source j : E d → ℝ) = ((H.certificate j).input : E d → ℝ) := by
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
  exact ⟨F,fun _ => rfl,fun _ => rfl⟩

end RitzPk.Completion.PersistentFixed
