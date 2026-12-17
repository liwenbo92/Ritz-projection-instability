import RitzPk.HostV9Make
import RitzPk.HostV9Insertion
noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution.V09
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

theorem theorem_D1 (hd : 2 ≤ d) (hk : 1 ≤ k)
    (A : AffineBasis (Fin (d+1)) ℝ (E d)) (L : ℝ) (hL : 1 ≤ L) :
    ∃ κ L' c ρ B γ c₀ E₀ : ℝ,
      0 < κ ∧ 0 < L' ∧ 0 < c ∧ c ≤ 1 ∧ 0 < ρ ∧ ρ < 1 ∧ 1 < B ∧ 1 < γ ∧
      0 < c₀ ∧ 0 < E₀ ∧
      ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D) (i : Fin R.mesh.n),
        (R.mesh.T i).refCell = affineBasisHull A → Controlled R i L →
        ∀ n : ℕ, Nonempty (Step hd R i k n κ L' c ρ B γ c₀ E₀) := by
  obtain ⟨S⟩ := Completion.enclosedSeedExists d k hd hk
  obtain ⟨I,_⟩ := S.canonicalInputs_with_rate_of_two_le hk hd
  obtain ⟨c,C,κ,L',hc,_,hC,hκ,hL',go⟩ :=
    insertion hd hk (canonicalReferenceBasis S) A (S.geometry.completedMesh 0)
      (canonicalReference_domain S) (canonicalBounds S hk I) L (zero_lt_one.trans_le hL)
  have hg : 0 < I.growth := zero_lt_one.trans I.growth_gt_one
  have hh : ∀ n : ℕ, I.ratio^n < I.growth := fun _ =>
    (pow_le_one₀ I.ratio_pos.le I.ratio_lt_one.le).trans_lt I.growth_gt_one
  let m := c*I.ratio^(6*I.intercept)/I.signal
  have hm : 0 < m := div_pos (mul_pos hc (pow_pos I.ratio_pos _)) I.signal_pos
  refine ⟨κ,L',min 1 m,I.ratio^(6*I.slope)/I.growth,I.growth/I.ratio^(2*I.slope),
    I.growth,I.signal/4/C,C*I.signal/I.ratio^(2*I.intercept),hκ,hL',lt_min one_pos hm,
    min_le_left _ _,div_pos (pow_pos I.ratio_pos _) hg,(div_lt_one hg).mpr (hh _),
    (one_lt_div (pow_pos I.ratio_pos _)).mpr (hh _),I.growth_gt_one,
    div_pos (div_pos I.signal_pos (by norm_num)) hC,
    div_pos (mul_pos hC I.signal_pos) (pow_pos I.ratio_pos _),?_⟩
  intro D R i hA hi n
  obtain ⟨Y⟩ := go D R i hA hi _ _ (canonicalInput S hk I n) rfl
  obtain ⟨hmn,hen⟩ := nonlinear_host_bases I.ratio I.signal c C I.growth
    I.intercept I.slope n I.ratio_pos I.signal_pos hg
  apply make_step hd hC (pow_pos I.ratio_pos _) (mul_pos I.signal_pos (pow_pos hg _)) Y
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ m)
      (pow_nonneg (div_pos (pow_pos I.ratio_pos _) hg).le _)).trans hmn.ge
  · exact hen
  · ring

end RitzPk.Resolution.V09
