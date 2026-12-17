import RitzPk.FitV8Sharp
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
theorem local_probe (F : StrongFamily B k hd .nonnegative C ell Λ ν) (j : ℕ)
    (hD : D ≤ B) (hF : (F.stage j).ambientSpace B (F.inner j) =
      extendedTrial D B hD (M.pkStage k).V)
    (Z : SignedStageCertificate (M.pkStage k) K s r)
    (L : PlacedLocality Z V)
    (hr : 0 < r) (hs : H01_dirichlet D (H01_test D Z.input) Z.dual.val =
      C.signal * C.growth^j * r)
    (he : 3 ≤ d → 1 ≤ j →
      ‖H01_gradient D (H01_test D Z.input)‖ ≤ C.sourceEnergy * (1/2 : ℝ)^j) :
    ∃ D : Probe F j V, D.profile = L.profile := by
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
    signal := ?_ },rfl⟩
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

end RitzPk.Completion.Public.PolynomialHistory.Twin
