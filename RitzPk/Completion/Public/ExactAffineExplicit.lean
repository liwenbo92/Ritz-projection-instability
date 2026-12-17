import RitzPk.Completion.Public.ExactAffineInputs

/-!
# Reading an exact affine family on a single physical domain

The statements below eliminate the sum type of mesh stages and the
dependent stage domains. The projection in the conclusion acts on the
full space of degree at most k on the displayed mesh. The ambient
projection on the same domain is identified with this projection.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Completion
open scoped ENNReal Distributions Topology
variable {d : ℕ}

/-- The actual Dirichlet Ritz map for all degree-k pieces of the mesh. -/
abbrev meshRitz (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (k : ℕ) (M : BoundaryFittedMesh Ω) :
    H01 Ω →L[ℝ] H01 Ω :=
  simplicialPkRitz hd Ω hΩ k M.complex M.finite_faces M.carrier_eq

theorem meshRitz_variational (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (k : ℕ) (M : BoundaryFittedMesh Ω)
    (u : H01 Ω) :
    meshRitz hd Ω hΩ k M u ∈ simplicialFullPk Ω k M.complex ∧
    ∀ v : simplicialFullPk Ω k M.complex,
      H01_dirichlet Ω (meshRitz hd Ω hΩ k M u) v.val = H01_dirichlet Ω u v.val :=
  ⟨simplicialPkRitz_mem hd Ω hΩ k M.complex M.finite_faces M.carrier_eq u,
    simplicialPkRitz_variational hd Ω hΩ k M.complex M.finite_faces M.carrier_eq u⟩

private theorem affineStage_view (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) {k : ℕ} (S : PhysicalStage d k)
    (hin : S.trial.D ≤ Ω) (he : S.trial.D = Ω) (ha : S.IsAffine)
    (w : TestFunction S.trial.D ℝ ⊤) (κ : ℝ) (hb : S.ShapeBound κ) :
    ∃ (M : BoundaryFittedMesh Ω) (W : TestFunction Ω ℝ ⊤),
      M.ShapeBound κ ∧ M.maxDiameter = S.maximum ∧ M.minDiameter = S.minimum ∧
      (W : E d → ℝ) = (w : E d → ℝ) ∧
      eLpNorm (W : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d))) = S.sourceNorm w ∧
      ‖H01_gradient Ω (H01_test Ω W)‖ = ‖H01_gradient S.trial.D (H01_test _ w)‖ ∧
      physicalEssentialSup Ω (meshRitz hd Ω hΩ k M (H01_test Ω W)) = S.output hd w ∧
      meshRitz hd Ω hΩ k M = S.ambientOperator Ω hin hd ∧
      simplicialFullPk Ω k M.complex = S.ambientSpace Ω hin := by
  cases S with
  | mapped => exact False.elim ha
  | affine D hD M =>
    change D = Ω at he
    subst D
    refine ⟨M,w,hb,rfl,rfl,rfl,rfl,rfl,?_,?_,?_⟩
    · exact congrArg (fun R : H01 Ω →L[ℝ] H01 Ω =>
        physicalEssentialSup Ω (R (H01_test Ω w))) (affineTrialStage_ritz Ω hΩ k M hd).symm
    · rw [show meshRitz hd Ω hΩ k M = (affineTrialStage Ω hΩ k M).ritz hd from
        (affineTrialStage_ritz Ω hΩ k M hd).symm]
      rfl
    · change simplicialFullPk Ω k M.complex =
        extendedTrial Ω Ω hin (simplicialFullPk Ω k M.complex)
      ext u
      constructor
      · exact fun hu => ⟨u,hu,rfl⟩
      · rintro ⟨v,hv,he⟩
        change v = u at he
        exact he ▸ hv

/-- Expanded exact-domain conclusion with one sequence for all logarithmic
powers, all fixed inputs in the convergence assertion and the vanishing
input-energy estimate in dimensions at least three. -/
def ExplicitAffineStrong (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (k : ℕ) (ell : ℝ) : Prop :=
  ∃ (K : Set (E d)) (c γ κ C_E : ℝ),
    IsCompact K ∧ K ⊆ (Ω : Set (E d)) ∧ 0 < c ∧ 1 < γ ∧ 0 < κ ∧ 0 ≤ C_E ∧
    ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ (M : ℕ → BoundaryFittedMesh Ω) (W : ℕ → TestFunction Ω ℝ ⊤) (B : ℝ),
      0 < B ∧
      (∀ J, (M J).ShapeBound κ) ∧
      (∀ J, tsupport (W J : E d → ℝ) ⊆ K) ∧
      (∀ J x, 0 ≤ W J x) ∧
      (∀ J, eLpNorm (W J : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d))) = 1) ∧
      Tendsto (fun J => (M J).maxDiameter) atTop (𝓝 0) ∧
      (∀ J, 1 ≤ J → 0 < (M J).minDiameter) ∧
      (∀ J, 1 ≤ J → Λ * (M J).maxDiameter ^ ν ≤ (M J).minDiameter) ∧
      (∀ J, 1 ≤ J → 1 + |Real.log ((M J).minDiameter / ell)| ≤ B * (1 + (J : ℝ))) ∧
      (∀ J, physicalEssentialSup Ω (meshRitz hd Ω hΩ k (M J) (H01_test Ω (W J))) ≠ ⊤) ∧
      (∀ J, 1 ≤ J → c * γ ^ J ≤
        (physicalEssentialSup Ω (meshRitz hd Ω hΩ k (M J) (H01_test Ω (W J)))).toReal) ∧
      (3 ≤ d → ∀ J, 1 ≤ J → ‖H01_gradient Ω (H01_test Ω (W J))‖ ≤ C_E * (1/2 : ℝ)^J) ∧
      (∀ p : ℝ, Tendsto (fun J =>
        (physicalEssentialSup Ω (meshRitz hd Ω hΩ k (M J) (H01_test Ω (W J)))).toReal /
        (1 + |Real.log ((M J).minDiameter / ell)|) ^ p) atTop atTop) ∧
      (∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
        ∃ v : simplicialFullPk Ω k (M J).complex, ‖u - v.val‖ < ε) ∧
      (∀ u : H01 Ω, Tendsto (fun J =>
        ‖H01_gradient Ω (u - meshRitz hd Ω hΩ k (M J) u)‖) atTop (𝓝 0)) ∧
      (∀ u : H01 Ω, Tendsto (fun J =>
        ‖u - meshRitz hd Ω hΩ k (M J) u‖) atTop (𝓝 0))

theorem explicitAffineStrong_of_G01 (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (k : ℕ) (ell : ℝ)
    (h : Completion.Public.ExactAffineStrong Ω k hd ell) :
    ExplicitAffineStrong hd Ω hΩ k ell := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C.support,C.signal,C.growth,C.shape,C.sourceEnergy,C.compact,C.inside,
    C.signal_pos,C.growth_gt_one,C.shape_pos,C.sourceEnergy_nonneg,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,he,ha,happrox,hgrad,hconv⟩ := hC Λ ν hΛ hν
  choose M W hshape hmax hmin hval hnorm henergy hout hR hV using
    fun J => affineStage_view hd Ω hΩ (F.stage J) (F.inner J) (he J) (ha J)
      (F.source J) C.shape (F.shape J)
  refine ⟨M,W,F.logConstant,F.logConstant_pos,hshape,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro J
    rw [hval J]
    exact F.sourceSupport J
  · intro J x
    exact (congrFun (hval J) x).symm ▸ F.positive_source J x
  · exact fun J => (hnorm J).trans (F.sourceUnit J)
  · simpa only [hmax] using F.maximumTendsToZero
  · intro J hJ
    rw [hmin]
    exact F.minimumPos J hJ
  · intro J hJ
    rw [hmin,hmax]
    exact F.grading J hJ
  · intro J hJ
    rw [hmin]
    exact F.linearLog J hJ
  · intro J
    rw [hout]
    exact F.finite_output J
  · intro J hJ
    rw [hout]
    exact F.growth J hJ
  · intro hd' J hJ
    rw [henergy]
    exact F.energy hd' J hJ
  · intro p
    simp only [hout,hmin]
    exact F.all_real_log_powers p
  · intro u ε hε
    filter_upwards [happrox u ε hε] with J hJ
    rw [hV]
    exact hJ
  · intro u
    simp only [hR]
    exact hgrad u
  · intro u
    simp only [hR]
    exact hconv u

end RitzPk
