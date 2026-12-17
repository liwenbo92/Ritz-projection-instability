import RitzPk.Certificates.CanonicalSchedule
import RitzPk.Seeds.PhysicalFrame

/-! Calibrate the actual dual downward to an exact signed target.
Required before H §10; source, reaction, and dual-gradient bound must
refer to the same physical finite element. Also bind the generic tree
consumer to actual affine meshes rather than a user-selected subspace. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped ENNReal Distributions
variable {d : ℕ}

/-- The actual signal is calibrated, not a lower bound renamed as an
exact value. A negative original signal is corrected by the dual sign. -/
theorem calibrate_stage_dual {T : TrialStage d} {K : Set (E d)} {s C : ℝ}
    (P : PositiveStageCertificate T K s C) (hs : 0 < s) :
    ∃ z : T.V,
      H01_dirichlet T.D (H01_test T.D P.input) z = s ∧
      (∀ v : T.V, |H01_dirichlet T.D v z| ≤ C*(physicalEssentialSup T.D v).toReal) ∧
      ‖H01_gradient T.D z‖ ≤ ‖H01_gradient T.D P.dual‖ := by
  let a := H01_dirichlet T.D (H01_test T.D P.input) P.dual
  have ha : a ≠ 0 := by
    intro h
    have hp := P.signal_bound
    change s ≤ |a| at hp
    rw [h,abs_zero] at hp
    linarith
  let t := s/a
  have ht : |t| ≤ 1 := by
    dsimp [t]; rw [abs_div,abs_of_pos hs]
    exact (div_le_one (abs_pos.mpr ha)).mpr P.signal_bound
  refine ⟨t • P.dual,?_,?_,?_⟩
  · change inner ℝ (H01_gradient T.D (H01_test T.D P.input)) (H01_gradient T.D (t • (P.dual : H01 T.D))) = s
    rw [map_smul,real_inner_smul_right]
    change t*a = s
    dsimp [t]; field_simp [ha]
  · intro v
    change |inner ℝ (H01_gradient T.D (v : H01 T.D)) (H01_gradient T.D (t • (P.dual : H01 T.D)))| ≤ _
    rw [map_smul,real_inner_smul_right,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (P.allProbe v)
  · change ‖H01_gradient T.D (t • (P.dual : H01 T.D))‖ ≤ _
    rw [map_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht

set_option maxHeartbeats 600000 in
/-- The same physical pointwise gradient bound gives the actual H01
energy budget. The input is a genuine smooth compactly supported test. -/
theorem test_gradient_energy_le (Q : TopologicalSpace.Opens (E d)) (u v : TestFunction Q ℝ ⊤)
    (h : ∀ x, ‖gradient (u : E d → ℝ) x‖ ≤ ‖gradient (v : E d → ℝ) x‖) :
    ‖H01_gradient Q (H01_test Q u)‖ ≤ ‖H01_gradient Q (H01_test Q v)‖ := by
  have hsq (w : TestFunction Q ℝ ⊤) : ‖H01_gradient Q (H01_test Q w)‖^2 =
      ∫ x : E d, ‖gradient (w : E d → ℝ) x‖^2 := by
    rw [← H01_dirichlet_self_eq_norm_gradient_sq,H01_dirichlet_eq_integral]
    apply integral_congr_ae
    filter_upwards [testPairLinear_gradient_ae Q w] with x hx
    change inner ℝ ((testPairLinear Q w).2 x) ((testPairLinear Q w).2 x) = _
    rw [hx,real_inner_self_eq_norm_sq]
  have hint (w : TestFunction Q ℝ ⊤) : Integrable (fun x : E d => ‖gradient (w : E d → ℝ) x‖^2) volume := by
    have hC1 : ContDiff ℝ 1 (w : E d → ℝ) := w.contDiff.of_le (by simp)
    have hcont : Continuous (gradient (w : E d → ℝ)) :=
      (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
        (hC1.continuous_fderiv (by norm_num))
    have hc : HasCompactSupport (w : E d → ℝ) := w.hasCompactSupport
    have hg := RitzMain.Analysis.WeakGradient.hasCompactSupport_gradient hc
    have hsupp : HasCompactSupport (fun x : E d => ‖gradient (w : E d → ℝ) x‖ ^ 2) :=
      HasCompactSupport.comp_left (g := fun z : E d => ‖z‖ ^ 2) hg (by simp)
    exact (hcont.norm.pow 2).integrable_of_hasCompactSupport hsupp
  have hle : (∫ x : E d, ‖gradient (u : E d → ℝ) x‖^2) ≤ ∫ x : E d, ‖gradient (v : E d → ℝ) x‖^2 :=
    integral_mono (hint u) (hint v) (fun x => pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
  rw [← hsq u,← hsq v] at hle
  nlinarith [norm_nonneg (H01_gradient Q (H01_test Q u)),norm_nonneg (H01_gradient Q (H01_test Q v))]

/-- Literal geometric binding for a canonical tree family. The equality
of actual stage records forces the full affine Pk space at every depth.
The physical mesh, complete fixed outer boundary, and uniform size/shape
bounds must be constructed; they are not consequences of the tree algebra.
This intentionally does not package the H §10 all-free-probe reaction
or canonical derivative bounds as automatic global consequences. -/
structure CanonicalAffineGeometry (Q : TopologicalSpace.Opens (E d))
    (hQ : Bornology.IsBounded (Q : Set (E d))) (k : ℕ) (stage : ℕ → TrialStage d)
    (κ cm τ : ℝ) where
  template : BoundaryFittedMesh Q
  mesh : ℕ → BoundaryFittedMesh Q
  stageEq : ∀ D, stage D = affineTrialStage Q hQ k (mesh D)
  shape : ∀ D, (mesh D).ShapeBound κ
  fixedBoundary : ∀ D, traceFaceSets (mesh D) (frontier (Q : Set (E d))) =
    traceFaceSets template (frontier (Q : Set (E d)))
  minBound : ∀ D, cm*τ^D ≤ (mesh D).minDiameter

/-- Extract an actual affine completion from the abstract conditional
certificate by the genuine geometry binding. No coefficient subspace
can masquerade as the full space. -/
def CanonicalAffineGeometry.completion {Q : TopologicalSpace.Opens (E d)}
    {hQ : Bornology.IsBounded (Q : Set (E d))} {k : ℕ} {stage : ℕ → TrialStage d}
    {κ cm τ : ℝ} (A : CanonicalAffineGeometry Q hQ k stage κ cm τ)
    (D : ℕ) {K : Set (E d)} (hK : K ⊆ (Q : Set (E d))) {s C : ℝ}
    (P : PositiveStageCertificate (stage D) K s C) : AffineCompletion Q hQ k K s C κ :=
  ⟨A.mesh D,(A.stageEq D) ▸ P,A.shape D,hK⟩
end RitzPk
