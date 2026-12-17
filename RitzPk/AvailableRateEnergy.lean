import RitzPk.CanonicalRate
import RitzPk.Completion.Public.AvailableScaleSeed

/-!
# The copied source energy on the actual supplied mixed mesh

Only the dual is renormalized. There is no use of the minimum scale
of the deeper cap in the estimate for the growth of source energy.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.EnclosedSeed.AvailableHostFilling
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory
open Public.AvailableHost
open scoped Classical Distributions ENNReal

variable {n k : ℕ} {S : EnclosedSeed (n+1) k} {hk : 0<k} {I : S.CanonicalInputs hk}
  {D : TopologicalSpace.Opens (E (n+1))} {M : MappedMesh D} {host : Fin M.n}
  {haffine : M.WholeMapAffine host} {center : E (n+1)} {ρ a b κ : ℝ}
  {hρ : 0<ρ} {N : ℕ} {hH : 0<Metric.diam (M.T host).cell}
  (F : S.AvailableHostFilling hk I M host haffine center ρ a b κ hρ N hH)

theorem mappedCertificate_exact (hface : M.FaceToFace) (hd : 2 ≤ n+1) (J : ℕ) :
    ‖H01_gradient D (H01_test _ (F.mappedCertificate hface hd J).input)‖^2 =
      (Metric.diam (M.T host).cell*ρ)^((n+1)-2) *
        ‖H01_gradient S.geometry.outer (H01_test _ (I.input J).w)‖^2 := by
  change ‖H01_gradient D (H01_test _ (affineExtendTest
      (F.placed_open_inside.trans (hostOpen_inside M host))
      (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E (n+1)))
        F.placement F.scale_pos.ne' S.geometry.outer (I.input J).w)))‖^2 = _
  rw [affineExtendTest_gradient]
  exact similarityTestFunction_gradient_norm_sq hd _ _ F.scale_pos _ _

theorem mappedCertificate_rate (hface : M.FaceToFace) (hd : 2 ≤ n+1) (J : ℕ)
    (L : ℝ)
    (he : ‖H01_gradient S.geometry.outer (H01_test _ (I.input J).w)‖ ≤
      L * (S.geometry.copiedNormBase S.frozen.β)^J) :
    ‖H01_gradient D (H01_test _ (F.mappedCertificate hface hd J).input)‖^2 ≤
      (ρ^((n+1)-2)*L^2) * (Metric.diam (M.T host).cell)^((n+1)-2) *
        (S.geometry.copiedEnergyBase S.frozen.β)^J := by
  rw [F.mappedCertificate_exact hface hd J]
  have hb : 0 < Metric.diam (M.T host).cell*ρ := mul_pos hH hρ
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 2)
    (pow_nonneg hb.le ((n+1)-2))).trans_eq ?_
  rw [mul_pow,mul_pow,pow_right_comm (S.geometry.copiedNormBase S.frozen.β),
    S.geometry.copiedNormBase_sq]
  ring

end RitzPk.Completion.EnclosedSeed.AvailableHostFilling
