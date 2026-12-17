import RitzPk.Completion.Planar.ReceiverAffineTrials
import Ritz71.Core.StandardTriangleArea

/-!
# Exact physical integrals of the affine receiver competitors

The protected P1 standard-triangle area theorem is reused without any
edit. Its affine-image argument is applied here to arbitrary real planar
vertices. The actual Fréchet gradient of each affine trial cell is the
Riesz vector of its affine linear part. Hence its physical Dirichlet
integral is exactly area times gradient square, and the two vertex
differences give the explicit determinant formula for that gradient.

The final theorem is an exact eight-cell integral formula for the
improved receiver trial. It is not a stored matrix substituted for the
integral, a finite-element computation, or an asymptotic uniformity claim.
The remaining singular-limit estimates can now target this finite formula.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open RitzMain.Geometry.AffineInterpolation RitzMain.Geometry.OrderedRefinement
open RitzPk.PlanarGeometry Ritz71.TriangleArea
open scoped BigOperators Classical ENNReal

def realTriangle (v : Fin 3 → E 2) : Set (E 2) := convexHull ℝ (range v)

def realTriangleAffine (v : Fin 3 → E 2) : E 2 →ᵃ[ℝ] E 2 :=
  AffineMap.const ℝ (E 2) (v 0)+(planeColumns (v 1-v 0) (v 2-v 0)).toAffineMap

theorem realTriangleAffine_vertex (v : Fin 3 → E 2) (i : Fin 3) :
    realTriangleAffine v (standardPoints i)=v i := by
  fin_cases i <;> simp [realTriangleAffine,standardPoints,planeColumns]

theorem realTriangle_eq_affine_standard (v : Fin 3 → E 2) :
    realTriangle v=realTriangleAffine v '' standardTriangle := by
  rw [standardTriangle_eq_convexHull,AffineMap.image_convexHull]
  have hr : realTriangleAffine v '' range standardPoints=range v := by
    ext z
    constructor
    · rintro ⟨y,⟨i,rfl⟩,rfl⟩
      exact ⟨i,(realTriangleAffine_vertex v i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨standardPoints i,mem_range_self i,realTriangleAffine_vertex v i⟩
  rw [hr]
  rfl

/-- Real physical vertices and degenerate triangles are both allowed.
The standard triangle comes from the protected P1 source theorem. -/
theorem realTriangle_volume (v : Fin 3 → E 2) :
    volume (realTriangle v)=ENNReal.ofReal (|planeCross (v 1-v 0) (v 2-v 0)|/2) := by
  rw [realTriangle_eq_affine_standard]
  have himage : realTriangleAffine v '' standardTriangle=
      (fun y : E 2 => v 0+y) ''
        (planeColumns (v 1-v 0) (v 2-v 0) '' standardTriangle) := by
    rw [image_image]
    rfl
  rw [himage,image_add_left,measure_preimage_add,volume.addHaar_image_linearMap,
    planeColumns_det,standardTriangle_volume,← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  ring

theorem realTriangle_volume_real (v : Fin 3 → E 2) :
    volume.real (realTriangle v)=|planeCross (v 1-v 0) (v 2-v 0)|/2 := by
  change (volume (realTriangle v)).toReal=_
  rw [realTriangle_volume,ENNReal.toReal_ofReal (by positivity)]

theorem realTriangle_affine_energy (v : Fin 3 → E 2) (f : E 2 →ᵃ[ℝ] ℝ) :
    (∫ z in realTriangle v, ‖gradient f z‖^2)=
      (|planeCross (v 1-v 0) (v 2-v 0)|/2)*‖affineRieszGradient f‖^2 := by
  simp_rw [affine_gradient_eq_riesz]
  rw [setIntegral_const,realTriangle_volume_real,smul_eq_mul]

def realTriangleNodalGradient (v : Fin 3 → E 2) (w : Fin 3 → ℝ) : E 2 :=
  stripPoint
    (((w 1-w 0)*(v 2 1-v 0 1)-(w 2-w 0)*(v 1 1-v 0 1))/
      planeCross (v 1-v 0) (v 2-v 0))
    (((v 1 0-v 0 0)*(w 2-w 0)-(v 2 0-v 0 0)*(w 1-w 0))/
      planeCross (v 1-v 0) (v 2-v 0))

/-- The gradient formula is proved from the actual affine edge pairings.
It applies to the full affine trial polynomial, not to arbitrary H1
point values or to a reduced minimization space. -/
theorem realTriangleNodalGradient_eq (v : Fin 3 → E 2)
    (hdet : planeCross (v 1-v 0) (v 2-v 0) ≠ 0) (f : E 2 →ᵃ[ℝ] ℝ) :
    affineRieszGradient f=realTriangleNodalGradient v (f ∘ v) := by
  have h1 := affineRieszGradient_inner_sub f (v 1) (v 0)
  have h2 := affineRieszGradient_inner_sub f (v 2) (v 0)
  simp only [plane_inner,PiLp.sub_apply] at h1 h2
  have hd : (v 1 0-v 0 0)*(v 2 1-v 0 1)-
      (v 1 1-v 0 1)*(v 2 0-v 0 0) ≠ 0 := hdet
  ext a
  fin_cases a <;>
    simp only [realTriangleNodalGradient,stripPoint,Function.comp_apply,
      planeCross,PiLp.sub_apply]
  · change affineRieszGradient f 0 = _
    apply (eq_div_iff hd).mpr
    linear_combination (v 2 1-v 0 1)*h1-(v 1 1-v 0 1)*h2
  · change affineRieszGradient f 1 = _
    apply (eq_div_iff hd).mpr
    linear_combination (v 1 0-v 0 0)*h2-(v 2 0-v 0 0)*h1

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

theorem receiverAffineField_energy_formula (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (values : Fin 14 → ℝ) :
    matchedEnergy (receiverAffineField hk hsg values) (receiverAffineField hk hsg values)=
      ∑ i : Fin 8,
        (|planeCross
          (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex i) 1-
            frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex i) 0)
          (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex i) 2-
            frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex i) 0)|/2)*
          ‖affineRieszGradient (receiverAffineCell hsg values i)‖^2 := by
  simp only [matchedEnergy,real_inner_self_eq_norm_sq]
  apply Finset.sum_congr rfl
  intro i hi
  change (∫ z in frameTriangle alpha p (receiverFrameIndex i),
    ‖gradient (receiverAffineCell hsg values i) z‖^2)=_
  rw [← receiverSource_frameBasis_hull hsg]
  exact realTriangle_affine_energy _ _

/-- Exact physical energy for the improved positive-width trial. -/
theorem receiverSharpTrial_energy_formula (hk : 0 < k)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    matchedEnergy (receiverSharpTrial hk hsg) (receiverSharpTrial hk hsg)=
      ∑ i : Fin 8,
        (|planeCross
          (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex i) 1-
            frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex i) 0)
          (frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex i) 2-
            frameBasis alpha p.u p.eta p.zeta p.epsilon hsg (receiverFrameIndex i) 0)|/2)*
          ‖affineRieszGradient
            (receiverAffineCell hsg (fun v => receiverSharpVertexValue p v-p.eta*alpha) i)‖^2 :=
  receiverAffineField_energy_formula hk hsg _

end RitzPk.Completion.Planar
