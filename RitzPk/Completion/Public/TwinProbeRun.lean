import RitzPk.Completion.Public.TwinProbe
import RitzPk.Completion.Public.TwinProbeLocality
import RitzPk.Completion.Public.PersistentGeometricHistory
import RitzPk.Completion.Public.PolynomialFamily

/-! Attach the probe to the actual ambient stage. This is an additional
witness on the same mesh. We make no uniqueness claim about sources or
duals selected by the earlier existence proofs. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.SuppliedNormalized
open RitzPk.Completion.Geometry.PersistentCommonInput
open Set MeasureTheory
open scoped Classical ENNReal Distributions

section Ambient
variable {d k j : ℕ} {D B V : TopologicalSpace.Opens (E d)}
  {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
  {M : MappedMesh D} {K : Set (E d)} {s r : ℝ}

/-- Only the equality of the extended trial spaces needs to be
transported. The physical and original domains can be incomparable. -/
theorem probe_of_locality (F : StrongFamily B k hd .nonnegative C ell Λ ν) (j : ℕ)
    (hD : D ≤ B) (hF : (F.stage j).ambientSpace B (F.inner j) =
      extendedTrial D B hD (M.pkStage k).V)
    (Z : PositiveStageCertificate (M.pkStage k) K s r)
    (L : PlacedLocality (SignedStageCertificate.ofPositive Z) V)
    (hr : 0 < r) (hs : H01_dirichlet D (H01_test D Z.input) Z.dual.val =
      C.signal * C.growth^j * r)
    (he : 3 ≤ d → 1 ≤ j →
      ‖H01_gradient D (H01_test D Z.input)‖ ≤ C.sourceEnergy * (1/2 : ℝ)^j) :
    Nonempty (Probe F j V) := by
  let z : (F.stage j).ambientSpace B (F.inner j) :=
    ⟨H01_inclusion hD Z.dual.val,by rw [hF]; exact ⟨Z.dual.val,Z.dual.property,rfl⟩⟩
  refine ⟨{
    inside := L.inside.trans hD
    profile := L.profile
    bounds := L.profile_range
    peak := L.profile_peak
    energy := fun hd3 hj => L.profile_energy.trans_le (he hd3 hj)
    dual := z
    supported := ?_
    reaction := r
    reaction_pos := hr
    allProbe := ?_
    signal := ?_ }⟩
  · have hz : (show H01 D from Z.dual.val) = H01_inclusion L.inside L.localDual := L.dual_eq
    change SupportedDual B (H01_inclusion hD (show H01 D from Z.dual.val)) (V : Set (E d))
    rw [hz]
    exact inclusion_supported (L.inside.trans hD) L.localDual
  · intro v
    have hv : (v : H01 B) ∈ extendedTrial D B hD (M.pkStage k).V := hF.le v.property
    obtain ⟨u,hu,huv⟩ := hv
    change H01_inclusion hD u = (v : H01 B) at huv
    rw [← huv]
    change |H01_dirichlet B (H01_inclusion hD u) (H01_inclusion hD (show H01 D from Z.dual.val))| ≤ _
    simp only [H01_dirichlet,H01_inclusion_gradient]
    unfold physicalEssentialSup
    rw [inclusion_eLpNorm]
    exact Z.allProbe ⟨u,hu⟩
  · have hi : H01_test D Z.input = H01_inclusion L.inside (H01_test V L.profile) :=
      L.input_H01
    rw [hi] at hs
    change H01_dirichlet B (H01_inclusion (L.inside.trans hD) (H01_test V L.profile))
      (H01_inclusion hD (show H01 D from Z.dual.val)) = _
    simpa only [H01_dirichlet,H01_inclusion_gradient] using! hs

end Ambient

section Actual
variable {n k q start gap : ℕ} {err : ℝ → ℝ}
  {Ω B : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {W : Levels q err start gap} {ell Λ ν : ℝ}

/-- Use the same scalar argument for this particular certificate.
The conclusion concerns the source whose locality was just proved. -/
theorem probe_energy (W : Levels q err start gap)
    (S : Ready H (Calibration.base H) start gap) (hd3 : 3 ≤ n+1) (j : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (he : x^2 ≤
      A.structural.sourceEnergy^2 * dyadic (W.m j)^((n+1)-2) * Calibration.base H^j) :
    x ≤ A.structural.sourceEnergy * (1/2 : ℝ)^j := by
  apply energy_norm_finish _ _ hx A.structural.sourceEnergy_nonneg j
  have hu : dyadic (W.m j) ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hpow : dyadic (W.m j)^((n+1)-2) ≤ dyadic (gap*j) := by
    have h : dyadic (W.m j)^((n+1)-2) ≤ dyadic (W.m j) := by
      simpa only [pow_one] using pow_le_pow_of_le_one (dyadic_pos _).le hu
        (by omega : 1 ≤ (n+1)-2)
    exact h.trans (dyadic_le_of_le ((Nat.le_add_left _ _).trans (W.lower j)))
  calc
    _ ≤ A.structural.sourceEnergy^2 * dyadic (gap*j) * Calibration.base H^j :=
      he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (sq_nonneg _))
        (pow_nonneg S.beta_nonneg _))
    _ = A.structural.sourceEnergy^2 * (dyadic gap * Calibration.base H)^j := by
      simp only [mul_pow,dyadic,pow_mul,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (dyadic_pos _).le S.beta_nonneg) S.decay j) (sq_nonneg _)

set_option maxHeartbeats 1600000 in
theorem probe_at (Y : GeometricRun Ω A W) (S : Ready H (Calibration.base H) start gap)
    (hd : 2 ≤ n+1) (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν)
    (paid : W.Paid (charge H Λ ν) ν H.rho) (j : ℕ) :
    Nonempty (Probe ((Y.history hd).family S hd hell hΛ hν paid) j (localOpen (Y.patch j))) := by
  obtain ⟨Z,⟨L⟩,hs,he⟩ := exists_local_certificate (Y.patch j) hd (Y.faces j) (Y.supportInside j)
  let F := (Y.history hd).family S hd hell hΛ hν paid
  refine probe_of_locality (M := Y.mesh j) F j (Y.inner j) rfl Z L H.catalogue.reaction_pos ?_ ?_
  · exact hs.trans (A.signal_eq j).symm
  · intro hd3 _
    exact probe_energy (A := A) W S hd3 j (norm_nonneg _) he

end Actual

end RitzPk.Completion.Public.PolynomialHistory.Twin
