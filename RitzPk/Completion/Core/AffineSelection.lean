import RitzPk.Completion.Core.PhysicalFamilies

/-! Linear-clock selection from an actual affine supply.  This module
does the quantitative/public assembly; the supply producer is separate. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter
open scoped ENNReal Distributions Topology

variable {d : ℕ}

/-- All constants and actual completion meshes precede Lambda and nu. -/
structure AffineSupplyData (Ω : TopologicalSpace.Opens (E d))
    (D : ℕ → TopologicalSpace.Opens (E d))
    (hD : ∀ m, Bornology.IsBounded (D m : Set (E d))) (k : ℕ) where
  contained : ∀ m, D m ≤ Ω
  K : Set (E d)
  compact : IsCompact K
  inAmbient : K ⊆ (Ω : Set (E d))
  start : ℕ
  (a b rho B c gamma reaction shape energy : ℝ)
  a_pos : 0 < a
  a_le_one : a ≤ 1
  b_pos : 0 < b
  rho_pos : 0 < rho
  rho_lt_one : rho < 1
  B_nonneg : 0 ≤ B
  c_pos : 0 < c
  gamma_gt_one : 1 < gamma
  reaction_pos : 0 < reaction
  shape_pos : 0 < shape
  energy_nonneg : 0 ≤ energy
  supply : AffineSupply D hD k K start a b rho B c gamma reaction shape energy

namespace AffineSupplyData
variable {Ω : TopologicalSpace.Opens (E d)}
  {D : ℕ → TopologicalSpace.Opens (E d)}
  {hD : ∀ m, Bornology.IsBounded (D m : Set (E d))} {k : ℕ}
  (P : AffineSupplyData Ω D hD k)

def constants : StructuralConstants d Ω where
  support := P.K
  compact := P.compact
  inside := P.inAmbient
  signal := P.c / P.reaction
  growth := P.gamma
  shape := P.shape
  sourceEnergy := P.energy
  signal_pos := div_pos P.c_pos P.reaction_pos
  growth_gt_one := P.gamma_gt_one
  shape_pos := P.shape_pos
  sourceEnergy_nonneg := P.energy_nonneg

end AffineSupplyData

theorem logScale_change_unit (mu ell L : ℝ) (J : ℕ)
    (hmu : 0 < mu) (hell : 0 < ell)
    (h : 1 + |Real.log mu| ≤ L * (1 + (J : ℝ))) :
    logScale ell mu ≤ (L + |Real.log ell|) * (1 + (J : ℝ)) := by
  rw [logScale, Real.log_div hmu.ne' hell.ne']
  have hn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
  have ha := abs_sub (Real.log mu) (Real.log ell)
  have hm : 0 ≤ |Real.log ell| * (J : ℝ) := mul_nonneg (abs_nonneg _) hn
  nlinarith

/-- The index function and readiness witnesses are retained so background
geometry can be transferred at the exact same selected level. -/
structure SelectedAffineFamily {Ω : TopologicalSpace.Opens (E d)}
    {D : ℕ → TopologicalSpace.Opens (E d)}
    {hD : ∀ m, Bornology.IsBounded (D m : Set (E d))} {k : ℕ}
    (P : AffineSupplyData Ω D hD k) (hd : 2 ≤ d) (ell Λ ν : ℝ) where
  (n0 slope : ℕ)
  slope_ge_two : 2 ≤ slope
  ready : ∀ J, P.start ≤ linearLevel n0 slope J
  family : StrongFamily Ω k hd .nonnegative P.constants ell Λ ν
  stage_eq : ∀ J, family.stage J = PhysicalStage.affine
    (D (linearLevel n0 slope J)) (hD _)
    (P.supply.complete (linearLevel n0 slope J) (ready J) J).mesh

namespace AffineSupplyData
variable {Ω : TopologicalSpace.Opens (E d)}
  {D : ℕ → TopologicalSpace.Opens (E d)}
  {hD : ∀ m, Bornology.IsBounded (D m : Set (E d))} {k : ℕ}
  (P : AffineSupplyData Ω D hD k)

theorem select (hd : 2 ≤ d) (ell Λ ν : ℝ)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν) :
    Nonempty (SelectedAffineFamily P hd ell Λ ν) := by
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
  exact ⟨⟨n0, slope, hslope, ready, F, fun _ => rfl⟩⟩

end AffineSupplyData
end RitzPk.Completion
