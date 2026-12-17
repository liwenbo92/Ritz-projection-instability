import RitzPk.Completion.Core.ConnectedFiniteClearanceSupply

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzPk.Completion.Geometry Set MeasureTheory Filter
open scoped Topology ENNReal Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {Q : ConnectedFiniteClearanceHierarchy Ω}

namespace Geometry.ConnectedFiniteClearanceHierarchy

theorem index_le_level (Q : ConnectedFiniteClearanceHierarchy Ω) (m : ℕ) : m ≤ Q.level m := by
  have h := Nat.mul_le_mul_right m Q.skip_pos
  simp only [one_mul] at h
  exact h.trans (Nat.le_add_left _ _)

theorem level_linearLevel (Q : ConnectedFiniteClearanceHierarchy Ω) (n₀ M J : ℕ) :
    Q.level (linearLevel n₀ M J) = linearLevel (Q.start+Q.skip*n₀) (Q.skip*M) J := by
  simp only [level, linearLevel, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

end Geometry.ConnectedFiniteClearanceHierarchy

namespace ConnectedFiniteClearanceSupplyData
variable (P : ConnectedFiniteClearanceSupplyData Q k)

theorem selected_bounds (hd : 2 ≤ d) (Λ ν : ℝ) (hΛ : 0 < Λ) (hν : 1 < ν) :
    ∃ (n₀ M : ℕ) (ready : ∀ J, P.start ≤ linearLevel n₀ M J) (L : ℝ),
      2 ≤ M ∧ 0 < L ∧
      let S := fun J => P.complete (linearLevel n₀ M J) (ready J) J
      (∀ J, 1 ≤ J →
        0 < (S J).mesh.minDiameter ∧
        Λ*((S J).mesh.maxDiameter)^ν ≤ (S J).mesh.minDiameter ∧
        1+|Real.log (S J).mesh.minDiameter| ≤ L*(1+(J:ℝ)) ∧
        (S J).certificate.output hd ≠ ⊤ ∧
        (P.c/P.reaction)*P.gamma^J ≤ ((S J).certificate.output hd).toReal ∧
        (3 ≤ d → ‖H01_gradient (Q.domain (linearLevel n₀ M J))
          (H01_test _ (S J).certificate.input)‖ ≤ P.energy*(1/2:ℝ)^J)) ∧
      Tendsto (fun J => (S J).mesh.maxDiameter) atTop (𝓝 0) := by
  obtain ⟨mStar, hmStar, hsmall⟩ := exists_admissible_start P.b P.start
  obtain ⟨n₀, M, hn, hM, hth, hE⟩ :=
    linearLevel_exists P.a_pos P.b_pos P.rho_pos P.rho_lt_one P.B_nonneg hΛ hν mStar
  have ready (J : ℕ) : P.start ≤ linearLevel n₀ M J :=
    hmStar.trans (hn.trans (Nat.le_add_right _ _))
  let S := fun J => P.complete (linearLevel n₀ M J) (ready J) J
  let n' := Q.start+Q.skip*n₀
  let M' := Q.skip*M
  have hn' : mStar ≤ n' := hn.trans (Q.index_le_level n₀)
  have hM' : 2 ≤ M' := by
    have h := Nat.mul_le_mul_right M Q.skip_pos
    simp only [one_mul] at h
    exact hM.trans h
  have hlev (J : ℕ) :
      linearLevel n₀ M J ≤ linearLevel n' M' J := by
    rw [← Q.level_linearLevel]
    exact Q.index_le_level _
  have hth' (J : ℕ) :
      selectedScale P.a P.b P.rho Λ ν mStar J ≤ linearLevel n' M' J :=
    (hth J).trans (hlev J)
  have hmesh (J : ℕ) (_hJ : 1 ≤ J) :
      (S J).mesh.minDiameter ≤ (S J).mesh.maxDiameter ∧
      P.a*dyadic (linearLevel n' M' J)*P.rho^J ≤ (S J).mesh.minDiameter ∧
      (S J).mesh.maxDiameter ≤ P.b*dyadic (linearLevel n' M' J) := by
    simpa only [ConnectedFiniteClearanceHierarchy.scale, Q.level_linearLevel] using
      P.minmax (linearLevel n₀ M J) (ready J) J
  obtain ⟨L, hL, hgeom, href⟩ := linearLevel_mesh_finish
    P.a_pos P.a_le_one P.b_pos P.rho_pos P.rho_lt_one hΛ hν
    mStar n' M' hn' hM' hsmall hth'
    (fun J => (S J).mesh.minDiameter) (fun J => (S J).mesh.maxDiameter) hmesh
  refine ⟨n₀, M, ready, L, hM, hL, ?_, href⟩
  intro J hJ
  obtain ⟨hmin, hgrade, hlog⟩ := hgeom J hJ
  obtain ⟨hfin, hout⟩ := (S J).certificate.output_bound hd P.reaction_pos
  have hg : (P.c/P.reaction)*P.gamma^J ≤ ((S J).certificate.output hd).toReal := by
    convert hout using 1 <;> ring
  refine ⟨hmin, hgrade, hlog, hfin, hg, ?_⟩
  intro hd3
  have hclock : Q.scale (linearLevel n₀ M J)*P.B^J ≤ (1/4 : ℝ)^J := by
    change dyadic (Q.level (linearLevel n₀ M J))*P.B^J ≤ _
    exact (mul_le_mul_of_nonneg_right
      (dyadic_le_of_le (Q.index_le_level _)) (pow_nonneg P.B_nonneg J)).trans (hE J)
  apply energy_norm_finish _ P.energy (norm_nonneg _) P.energy_nonneg J
  exact (P.sourceEnergy hd3 _ (ready J) J).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hclock (sq_nonneg P.energy))

end ConnectedFiniteClearanceSupplyData

structure SelectedConnectedFiniteClearanceFamily (P : ConnectedFiniteClearanceSupplyData Q k)
    (hd : 2 ≤ d) (ell Λ ν : ℝ) where
  (n0 slope : ℕ)
  slope_ge_two : 2 ≤ slope
  ready : ∀ J, P.start ≤ linearLevel n0 slope J
  family : StrongFamily Ω k hd .nonnegative P.constants ell Λ ν
  stage_eq : ∀ J, family.stage J = PhysicalStage.affine
    (Q.domain (linearLevel n0 slope J)) (Q.domain_bounded _)
    (P.complete (linearLevel n0 slope J) (ready J) J).mesh

namespace ConnectedFiniteClearanceSupplyData
variable (P : ConnectedFiniteClearanceSupplyData Q k)

theorem select (hd : 2 ≤ d) (ell Λ ν : ℝ)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) :
    Nonempty (SelectedConnectedFiniteClearanceFamily P hd ell Λ ν) := by
  obtain ⟨n0, slope, ready, L, hslope, hL, hstage, hmesh⟩ := P.selected_bounds hd Λ ν hΛ hν
  let S := fun J => P.complete (linearLevel n0 slope J) (ready J) J
  let L' := L+|Real.log ell|
  have hL' : 0 < L' := add_pos_of_pos_of_nonneg hL (abs_nonneg _)
  have hlog : ∀ J : ℕ, 1 ≤ J →
      logScale ell (S J).mesh.minDiameter ≤ L'*(1+(J:ℝ)) := by
    intro J hJ
    exact logScale_change_unit _ ell L J (hstage J hJ).1 hell (hstage J hJ).2.2.1
  let F : StrongFamily Ω k hd .nonnegative P.constants ell Λ ν := {
    stage := fun J => .affine (Q.domain (linearLevel n0 slope J)) (Q.domain_bounded _) (S J).mesh
    inner := fun J => subset_closure.trans (Q.inside _)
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
        (c := P.c/P.reaction) (B := L')
        (hMin := fun J => (S J).mesh.minDiameter/ell)
        (inputNorm := fun _ => 1)
        (outputNorm := fun J => ((S J).certificate.output hd).toReal)
        P.gamma_gt_one (div_pos P.c_pos P.reaction_pos) hL'
        (fun _ _ => rfl) hlog (fun J hJ => (hstage J hJ).2.2.2.2.1) p hp
      simpa only [logScale, mul_one] using! h.1
  }
  exact ⟨⟨n0, slope, hslope, ready, F, fun _ => rfl⟩⟩

end ConnectedFiniteClearanceSupplyData
end RitzPk.Completion
