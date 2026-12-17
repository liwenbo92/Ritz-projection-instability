import RitzPk.PreservedHostSupply
import RitzPk.Analysis.AmbientPkRitz

/-!
# Bind the selected positive source to the same completed mesh

The ambient inequality uses the physical zero extension, only on the
actual stage datum. There is no assertion about restricting an arbitrary
ambient function to a zero-trace function on the smaller domain.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter
open scoped ENNReal Distributions Topology

variable {d : ℕ}

theorem PhysicalStage.ambient_output_eq {k : ℕ} (T : PhysicalStage d k)
    {Ω : TopologicalSpace.Opens (E d)} (h : T.trial.D ≤ Ω) (hd : 2 ≤ d)
    (w : TestFunction T.trial.D ℝ ⊤) :
    physicalEssentialSup Ω (T.ambientOperator Ω h hd (H01_test Ω (affineExtendTest h w))) =
      T.output hd w := by
  letI := T.trial.finite
  rw [affineExtendTest_H01]
  change physicalEssentialSup Ω
    (ambientTrialRitz T.trial.D Ω h T.trial.V hd T.trial.bounded (H01_inclusion h _)) = _
  rw [ambientTrialRitz_on_stage_input]
  exact inclusion_eLpNorm _ _ _ _ _

namespace StrongFamily
variable {k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)

def ambientSource (J : ℕ) : TestFunction Ω ℝ ⊤ := affineExtendTest (F.inner J) (F.source J)

def ambientOutput (J : ℕ) : ℝ≥0∞ :=
  physicalEssentialSup Ω ((F.stage J).ambientOperator Ω (F.inner J) hd
    (H01_test Ω (F.ambientSource J)))

def AmbientBounds : Prop :=
  ∀ J, 1 ≤ J →
    eLpNorm (F.ambientSource J : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d))) = 1 ∧
    (∀ x, 0 ≤ F.ambientSource J x) ∧
    F.ambientOutput J ≠ ⊤ ∧ C.signal * C.growth ^ J ≤ (F.ambientOutput J).toReal ∧
    (3 ≤ d → ‖H01_gradient Ω (H01_test Ω (F.ambientSource J))‖ ≤ C.sourceEnergy * (1/2 : ℝ)^J)

theorem ambientBounds : F.AmbientBounds := by
  intro J hJ
  rw [ambientOutput,ambientSource,(F.stage J).ambient_output_eq,
    affineExtendTest_gradient, affineExtendTest_eLpNorm]
  exact ⟨F.sourceUnit J,F.positive_source J,F.finite_output J,F.growth J hJ,
    fun hd3 => F.energy hd3 J hJ⟩

end StrongFamily

namespace AffineSupplyData
variable {Ω : TopologicalSpace.Opens (E d)}
  {D : ℕ → TopologicalSpace.Opens (E d)}
  {hD : ∀ m, Bornology.IsBounded (D m : Set (E d))} {k : ℕ}
  (P : AffineSupplyData Ω D hD k)

theorem select_actual (hd : 2 ≤ d) (ell Λ ν : ℝ)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∃ A : SelectedAffineFamily P hd ell Λ ν,
      ∀ J, (A.family.source J : E d → ℝ) =
        ((P.supply.complete (linearLevel A.n0 A.slope J) (A.ready J) J).certificate.input :
          E d → ℝ) := by
  obtain ⟨n0, slope, ready, L, hslope, hL, hstage, hmesh, hpoly⟩ :=
    affineSupply_strong hd D hD k P.K P.start P.a P.b P.rho P.B
      P.c P.gamma P.reaction P.shape P.energy P.a_pos P.a_le_one P.b_pos
      P.rho_pos P.rho_lt_one P.B_nonneg P.c_pos P.gamma_gt_one
      P.reaction_pos P.energy_nonneg P.supply Λ ν hΛ hν
  let S := fun J => P.supply.complete (linearLevel n0 slope J) (ready J) J
  let L' := L + |Real.log ell|
  have hL' : 0 < L' := add_pos_of_pos_of_nonneg hL (abs_nonneg _)
  have hlog : ∀ J : ℕ, 1 ≤ J →
      logScale ell (S J).mesh.minDiameter ≤ L' * (1 + (J : ℝ)) := by
    intro J hJ
    exact logScale_change_unit _ ell L J (hstage J hJ).1 hell (hstage J hJ).2.2.1
  let F : StrongFamily Ω k hd .nonnegative P.constants ell Λ ν :=
    { stage := fun J => .affine (D (linearLevel n0 slope J)) (hD _) (S J).mesh
      inner := fun J => P.contained _
      source := fun J => (S J).certificate.input
      sourceSupport := fun J => (S J).certificate.support
      supportInside := fun J => (S J).K_interior
      sourceSign := fun _ J => (S J).certificate.nonnegative
      sourceUnit := fun J => (S J).certificate.unit
      shape := fun J => (S J).shape
      minimumPos := fun J hJ => (hstage J hJ).1
      grading := fun J hJ => (hstage J hJ).2.1
      maximumTendsToZero := hmesh
      logConstant := L'
      logConstant_pos := hL'
      linearLog := hlog
      growth := fun J hJ => (hstage J hJ).2.2.2.2.1
      energy := fun hd3 J hJ => (hstage J hJ).2.2.2.2.2 hd3
      allLogPowers := by
        intro p hp
        have h := same_sequence_polylog (γ := P.gamma)
          (c := P.c / P.reaction) (B := L')
          (hMin := fun J => (S J).mesh.minDiameter / ell)
          (inputNorm := fun _ => 1)
          (outputNorm := fun J => ((S J).certificate.output hd).toReal)
          P.gamma_gt_one (div_pos P.c_pos P.reaction_pos) hL'
          (fun _ _ => rfl) hlog (fun J hJ => (hstage J hJ).2.2.2.2.1) p hp
        simpa only [logScale, mul_one] using! h.1 }
  exact ⟨⟨n0, slope, hslope, ready, F, fun _ => rfl⟩, fun _ => rfl⟩

end AffineSupplyData
end RitzPk.Completion
