import RitzPk.RatioV5Limit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace RitzPk.PlanarV5
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric InnerProductSpace
open scoped Classical ENNReal Topology Distributions ContDiff
local notation "V" => E 2
open LocalEnergy Completion RitzMain.Analysis.ScaleSelection
variable {Ω : TopologicalSpace.Opens V} (hΩ : Bornology.IsBounded (Ω : Set V))

def NormalizedConclusion (Ω : TopologicalSpace.Opens V)
    (hΩ : Bornology.IsBounded (Ω : Set V)) : Prop :=
  ∃ (K : Set V) (κ c γ D : ℝ),
    IsCompact K ∧ K ⊆ (Ω : Set V) ∧ 0 < κ ∧ 0 < c ∧ 1 < γ ∧ 0 ≤ D ∧
    ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ (M : ℕ → BoundaryFittedMesh Ω) (w : ℕ → TestFunction Ω ℝ ⊤) (b : ℝ),
      0 < b ∧
      (∀ j, (M j).ShapeBound κ ∧ tsupport (w j : V → ℝ) ⊆ K ∧
        (∀ x, 0 ≤ w j x) ∧ eLpNorm (w j : V → ℝ) ∞ (volume.restrict (Ω : Set V)) = 1 ∧
        volume.real (tsupport (w j : V → ℝ)) ≤ D*(M j).maxDiameter^2 ∧
        physicalEssentialSup Ω (H01_test Ω (w j) -
          meshRitz (by decide) Ω hΩ 1 (M j) (H01_test Ω (w j))) ≠ ⊤) ∧
      Tendsto (fun j => (M j).maxDiameter) atTop (𝓝 0) ∧
      (∀ j, 1 ≤ j → 0 < (M j).minDiameter ∧
        Λ*(M j).maxDiameter^ν ≤ (M j).minDiameter ∧
        1+|Real.log (M j).minDiameter| ≤ b*(1+(j:ℝ)) ∧
        c*γ^j ≤ outputSize (M j) hΩ (w j)) ∧
      Tendsto (fun j => errorSize (M j) hΩ (w j)) atTop atTop ∧
      (∀ᶠ j in atTop, 0 < (M j).maxDiameter^2 * maxHessian (w j)) ∧
      Tendsto (fun j => errorSize (M j) hΩ (w j) /
        ((M j).maxDiameter^2 * maxHessian (w j))) atTop (𝓝 0)

theorem canonical_ratio (hne : (Ω : Set V).Nonempty) (M₀ : BoundaryFittedMesh Ω)
    (H : AffineHierarchy Ω M₀) (S : EnclosedSeed 2 1) (I : S.CanonicalInputs (by decide)) :
    NormalizedConclusion Ω hΩ := by
  obtain ⟨D,P,hD,harea⟩ := S.localized_supply (by decide) I (by decide) Ω hΩ hne M₀ H
  refine ⟨P.K,P.shape,P.c/P.reaction,P.gamma,D,P.compact,P.inAmbient,P.shape_pos,
    div_pos P.c_pos P.reaction_pos,P.gamma_gt_one,hD,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨n,l,hr,b,_,hb,hstage,hfine,hpoly⟩ :=
    affineSupply_strong (by decide) (fun _ => Ω) (fun _ => hΩ) 1 P.K P.start
      P.a P.b P.rho P.B P.c P.gamma P.reaction P.shape P.energy P.a_pos P.a_le_one P.b_pos
      P.rho_pos P.rho_lt_one P.B_nonneg P.c_pos P.gamma_gt_one
      P.reaction_pos P.energy_nonneg P.supply Λ ν hΛ hν
  let Q := fun j => P.supply.complete (linearLevel n l j) (hr j) j
  let M := fun j => (Q j).mesh
  let w : ℕ → TestFunction Ω ℝ ⊤ := fun j => (Q j).certificate.input
  have he (j : ℕ) : ((Q j).certificate.output (by decide)).toReal = outputSize (M j) hΩ (w j) := by
    unfold outputSize
    rw [show meshRitz (by decide) Ω hΩ 1 (M j) = (affineTrialStage Ω hΩ 1 (M j)).ritz
      (by decide) from (affineTrialStage_ritz Ω hΩ 1 (M j) (by decide)).symm]
    rfl
  have hs (j : ℕ) := size_bounds (M j) hΩ hne (Q j).shape (w j) (Q j).certificate.unit
    (harea _ (hr j) j)
  have hy : Tendsto (fun j => outputSize (M j) hΩ (w j) /
      (1+|Real.log (M j).minDiameter|)) atTop atTop := by
    have ht := (hpoly 1 zero_le_one).1
    change Tendsto (fun j => ((Q j).certificate.output (by decide)).toReal /
      (1+|Real.log (M j).minDiameter|)^(1:ℝ)) atTop atTop at ht
    simpa only [Real.rpow_one,he] using ht
  have ha : 0 ≤ energyCost Ω P.shape := by
    have hl : 0 < domainLog Ω := zero_lt_two.trans_le (logCost_ge _ _)
    have hu := area_unit_pos
    unfold energyCost
    positivity
  have hc := ratio_convergence (A:=2*D*energyCost Ω P.shape) (by positivity)
    (fun j => le_add_of_nonneg_right (abs_nonneg (Real.log (M j).minDiameter)))
    (fun j => show 0 ≤ errorSize (M j) hΩ (w j) from ENNReal.toReal_nonneg)
    (fun j => (hs j).2) hy
  refine ⟨M,w,b,hb,fun j => ⟨(Q j).shape,(Q j).certificate.support,(Q j).certificate.nonnegative,
    (Q j).certificate.unit,harea _ (hr j) j,(hs j).1⟩,hfine,?_,?_,hc⟩
  · intro j hj
    obtain ⟨hμ,hg,hl,_,hY,_⟩ := hstage j hj
    exact ⟨hμ,hg,hl,hY.trans_eq (he j)⟩
  · apply Filter.tendsto_atTop.2
    intro a
    filter_upwards [hy.eventually (eventually_ge_atTop (max a 0 + 1))] with j hj
    have hn := le_max_right a (0 : ℝ)
    have h₀ := le_max_left a (0 : ℝ)
    have hl := (le_div_iff₀ (by positivity : 0 < 1+|Real.log (M j).minDiameter|)).mp hj
    have he' := (abs_le.mp (hs j).2.1).1
    nlinarith only [hl,he',h₀,mul_nonneg (by linarith : 0 ≤ max a 0+1)
      (abs_nonneg (Real.log (M j).minDiameter))]

theorem appendix_A1_normalized (hne : (Ω : Set V).Nonempty) (M₀ : BoundaryFittedMesh Ω) :
    NormalizedConclusion Ω hΩ := by
  obtain ⟨H⟩ := exists_affineHierarchy (by decide) Ω hΩ hne M₀
  obtain ⟨S⟩ := enclosedSeedExists 2 1 (by decide) (by decide)
  obtain ⟨I⟩ := S.canonicalInputs (by decide) (by decide)
  exact canonical_ratio hΩ hne M₀ H S I

end RitzPk.PlanarV5
