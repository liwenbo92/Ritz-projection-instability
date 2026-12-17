import RitzMain.Realization.PhysicalNodalGluing
import RitzMain.Realization.LocalFacetSimilarity
import RitzMain.Analysis.BarycentricStiffness

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open Set MeasureTheory

variable {d : ℕ}

def physicalSectionScale (c : E d) (H : ℝ) (z : E d) : E d := c + H • z

def physicalSectionScaleAffine (c : E d) (H : ℝ) : E d →ᵃ[ℝ] E d :=
  AffineMap.const ℝ _ c + (H • (LinearMap.id : E d →ₗ[ℝ] E d)).toAffineMap

theorem physicalSectionScaleAffine_apply (c : E d) (H : ℝ) (z : E d) :
    physicalSectionScaleAffine c H z = physicalSectionScale c H z := rfl

theorem physicalSectionScale_image_affineBasisHull (c : E d) (H : ℝ)
    (B : AffineBasis (Fin (d + 1)) ℝ (E d)) :
    physicalSectionScale c H '' affineBasisHull B =
      convexHull ℝ (physicalSectionScale c H '' range B) := by
  exact AffineMap.image_convexHull (physicalSectionScaleAffine c H) (range B)

theorem physicalSectionScale_injective (c : E d) {H : ℝ} (hH : H ≠ 0) :
    Function.Injective (physicalSectionScale c H) :=
  facetSimilarity_injective (LinearIsometryEquiv.refl ℝ (E d)) c hH

def physicalSectionScaleInverse (c : E d) (H : ℝ) : E d →ᵃ[ℝ] E d :=
  AffineMap.const ℝ _ (-(H⁻¹ • c)) +
    (H⁻¹ • (LinearMap.id : E d →ₗ[ℝ] E d)).toAffineMap

theorem physicalSectionScaleInverse_apply (c : E d) (H : ℝ) (z : E d) :
    physicalSectionScaleInverse c H z = H⁻¹ • (z - c) := by
  change -(H⁻¹ • c) + H⁻¹ • z = H⁻¹ • (z - c)
  rw [smul_sub]
  abel

theorem physicalSectionScaleInverse_scale (c : E d) {H : ℝ} (hH : H ≠ 0) (z : E d) :
    physicalSectionScaleInverse c H (physicalSectionScale c H z) = z := by
  rw [physicalSectionScaleInverse_apply, physicalSectionScale]
  have h : c + H • z - c = H • z := by abel
  rw [h, smul_smul, inv_mul_cancel₀ hH, one_smul]

theorem affineRieszGradient_comp_sectionScaleInverse (a : E d →ᵃ[ℝ] ℝ) (c : E d) (H : ℝ) :
    affineRieszGradient (a.comp (physicalSectionScaleInverse c H)) =
      H⁻¹ • affineRieszGradient a := by
  have h : ((a.comp (physicalSectionScaleInverse c H)).linear).toContinuousLinearMap =
      H⁻¹ • a.linear.toContinuousLinearMap := by
    ext z
    rw [smul_apply]
    change a.linear ((physicalSectionScaleInverse c H).linear z) = H⁻¹ • a.linear z
    have hz : (physicalSectionScaleInverse c H).linear z = H⁻¹ • z := by
      simp only [physicalSectionScaleInverse, AffineMap.add_linear, AffineMap.const_linear,
        zero_add]
      rfl
    rw [hz, map_smul]
  unfold affineRieszGradient
  rw [h, map_smul]

theorem volume_real_physicalSectionScale_image (c : E d) {H : ℝ} (hH : 0 < H)
    {S : Set (E d)} (hS : IsCompact S) :
    volume.real (physicalSectionScale c H '' S) = H ^ d * volume.real S := by
  have h := integral_facetSimilarity_on (LinearIsometryEquiv.refl ℝ (E d)) c hH hS
    (fun _ => (1 : ℝ))
  have h' : volume.real S = (H ^ d)⁻¹ * volume.real (physicalSectionScale c H '' S) := by
    simpa only [setIntegral_const, smul_eq_mul, mul_one, LinearIsometryEquiv.coe_refl, id_eq,
      physicalSectionScale, E, finrank_euclideanSpace_fin] using h
  rw [h', ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hH.ne'), one_mul]

end RitzMain.Analysis.Sobolev
