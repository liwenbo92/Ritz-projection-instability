import RitzPk.Completion.Planar.ReceiverAffineEnergy

/-!
# Exact removal of the physical receiver similarity from trial energy

The receiver placement has linear part a*(-X-Y,X-Y), where
 a=epsilon*u*(1-alpha)/2. Its determinant is 2*a^2, and the
physical affine gradient square is the material gradient square divided
by 2*a^2. Both factors are proved from the actual affine gradient and
literal cell vertices, then cancel in the actual Dirichlet integral.
The final formula has only u,eta,zeta and the eight material triangles.
It is an identity, not a limiting estimate or a reduced receiver solve.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open RitzPk.PlanarGeometry
open scoped BigOperators Classical

def receiverSimilarityPoint (b : E 2) (a : ℝ) (z : E 2) : E 2 :=
  b+a • stripPoint (-z 0-z 1) (z 0-z 1)

theorem receiverSimilarityPoint_x (b : E 2) (a : ℝ) (z : E 2) :
    receiverSimilarityPoint b a z 0=b 0+a*(-z 0-z 1) := rfl

theorem receiverSimilarityPoint_y (b : E 2) (a : ℝ) (z : E 2) :
    receiverSimilarityPoint b a z 1=b 1+a*(z 0-z 1) := rfl

theorem receiverStripPoint_x (x y : ℝ) : stripPoint x y 0=x := rfl
theorem receiverStripPoint_y (x y : ℝ) : stripPoint x y 1=y := rfl

theorem receiverSimilarityPoint_det (b : E 2) (a : ℝ) (v : Fin 3 → E 2) :
    planeCross (receiverSimilarityPoint b a (v 1)-receiverSimilarityPoint b a (v 0))
      (receiverSimilarityPoint b a (v 2)-receiverSimilarityPoint b a (v 0))=
      (2*a^2)*planeCross (v 1-v 0) (v 2-v 0) := by
  simp only [planeCross,PiLp.sub_apply,receiverSimilarityPoint_x,receiverSimilarityPoint_y]
  ring

theorem realTriangleNodalGradient_sub_constant
    (v : Fin 3 → E 2) (w : Fin 3 → ℝ) (c : ℝ) :
    realTriangleNodalGradient v (fun i => w i-c)=realTriangleNodalGradient v w := by
  have h (i j : Fin 3) : (w i-c)-(w j-c)=w i-w j := by ring
  simp only [realTriangleNodalGradient,h]

/-- Exact planar similarity law for the determinant formula. -/
theorem receiverSimilarityPoint_nodalGradient (b : E 2) {a : ℝ} (ha : a ≠ 0)
    (v : Fin 3 → E 2) (w : Fin 3 → ℝ)
    (hd : planeCross (v 1-v 0) (v 2-v 0) ≠ 0) :
    realTriangleNodalGradient (fun i => receiverSimilarityPoint b a (v i)) w=
      (2*a)⁻¹ • stripPoint
        (-(realTriangleNodalGradient v w) 0-(realTriangleNodalGradient v w) 1)
        ((realTriangleNodalGradient v w) 0-(realTriangleNodalGradient v w) 1) := by
  have hcoords {x y : E 2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
  apply hcoords <;>
    simp only [realTriangleNodalGradient,receiverSimilarityPoint_det b a v,
      receiverSimilarityPoint_x,receiverSimilarityPoint_y,PiLp.smul_apply,smul_eq_mul,
      receiverStripPoint_x,receiverStripPoint_y] <;>
    field_simp [ha,hd] <;> ring

/-- The Jacobian and physical gradient factors cancel in dimension two.
All terms refer to the actual affine function and the actual integral. -/
theorem receiverSimilarityPoint_affine_energy (b : E 2) {a : ℝ} (ha : a ≠ 0)
    (v : Fin 3 → E 2) (w : Fin 3 → ℝ)
    (hd : planeCross (v 1-v 0) (v 2-v 0) ≠ 0)
    (f : E 2 →ᵃ[ℝ] ℝ)
    (hf : ∀ i, f (receiverSimilarityPoint b a (v i))=w i) :
    (∫ z in realTriangle (fun i => receiverSimilarityPoint b a (v i)),
      ‖gradient f z‖^2)=
      (|planeCross (v 1-v 0) (v 2-v 0)|/2)*‖realTriangleNodalGradient v w‖^2 := by
  have hd' : planeCross
      (receiverSimilarityPoint b a (v 1)-receiverSimilarityPoint b a (v 0))
      (receiverSimilarityPoint b a (v 2)-receiverSimilarityPoint b a (v 0)) ≠ 0 := by
    rw [receiverSimilarityPoint_det]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hd
  rw [realTriangle_affine_energy,
    realTriangleNodalGradient_eq (fun i => receiverSimilarityPoint b a (v i)) hd' f]
  have hvalues : (f ∘ fun i => receiverSimilarityPoint b a (v i))=w := funext hf
  rw [hvalues,receiverSimilarityPoint_det,
    receiverSimilarityPoint_nodalGradient b ha v w hd]
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*a^2)]
  simp only [← real_inner_self_eq_norm_sq,plane_inner,
    PiLp.smul_apply,receiverStripPoint_x,receiverStripPoint_y,smul_eq_mul]
  field_simp [ha]
  ring

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def receiverMaterialLabel : Fin 8 → Fin 14 := ![6,9,2,8,10,11,12,13]

def receiverMaterialRatio (alpha : ℝ) (p : Parameters) : ℝ :=
  p.epsilon*p.u*(1-alpha)/2

def receiverMaterialOffset (alpha : ℝ) (p : Parameters) : E 2 :=
  ofPoint (centralChild alpha p.u p.eta p.epsilon 2)+
    receiverMaterialRatio alpha p • stripPoint 1 (-1)

def receiverMaterialCell (p : Parameters) (i : Fin 8) (j : Fin 3) : E 2 :=
  ofPoint (receiverVertices p.u p.eta p.zeta (receiverFaces i j))

theorem receiverMaterialLabel_face (i : Fin 8) (j : Fin 3) :
    frameFaces (receiverFrameIndex i) j=receiverMaterialLabel (receiverFaces i j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem receiverMaterialVertex_placement (alpha : ℝ) (p : Parameters) (v : Fin 8) :
    euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon (receiverMaterialLabel v)=
      receiverSimilarityPoint (receiverMaterialOffset alpha p) (receiverMaterialRatio alpha p)
        (ofPoint (receiverVertices p.u p.eta p.zeta v)) := by
  have hv : euclideanFullVertex alpha p.u p.eta p.zeta p.epsilon (receiverMaterialLabel v)=
      ofPoint (placement alpha p.u p.eta p.epsilon (receiverVertices p.u p.eta p.zeta v)) := by
    obtain ⟨h0,h1,h2,h3⟩ := receiver_placement_vertices alpha p.u p.eta p.epsilon
    fin_cases v
    · exact congrArg ofPoint h0.symm
    · exact congrArg ofPoint h1.symm
    · exact congrArg ofPoint h2.symm
    · exact congrArg ofPoint h3.symm
    all_goals rfl
  rw [hv]
  generalize receiverVertices p.u p.eta p.zeta v = z
  ext j <;> fin_cases j <;>
    norm_num [receiverOuter,receiverSimilarityPoint,receiverMaterialOffset,
      receiverMaterialRatio,placement,receiverJ,ofPoint,pairPlane,stripPoint] <;> ring

theorem receiverMaterialCell_det (p : Parameters) (i : Fin 8) :
    planeCross (receiverMaterialCell p i 1-receiverMaterialCell p i 0)
      (receiverMaterialCell p i 2-receiverMaterialCell p i 0)=
      receiverDet p.u p.eta p.zeta i := by
  rfl

theorem receiverMaterialCell_physical_positive
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 8) :
    0 < planeCross
      (receiverSimilarityPoint (receiverMaterialOffset alpha p) (receiverMaterialRatio alpha p)
          (receiverMaterialCell p i 1)-
        receiverSimilarityPoint (receiverMaterialOffset alpha p) (receiverMaterialRatio alpha p)
          (receiverMaterialCell p i 0))
      (receiverSimilarityPoint (receiverMaterialOffset alpha p) (receiverMaterialRatio alpha p)
          (receiverMaterialCell p i 2)-
        receiverSimilarityPoint (receiverMaterialOffset alpha p) (receiverMaterialRatio alpha p)
          (receiverMaterialCell p i 0)) := by
  simp only [receiverMaterialCell,← receiverMaterialVertex_placement,
    ← receiverMaterialLabel_face]
  have hfilled (j : Fin 3) :
      fullFilledFaces (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i)) j=
        frameFaces (receiverFrameIndex i) j := by
    fin_cases i <;> fin_cases j <;> rfl
  have hcode := fullFaces_positive_code (RitzPk.PlanarGeometry.frameIndex (receiverFrameIndex i))
  simp only [hfilled] at hcode
  have h := realizesSign_pos (full_realizes_code alpha p.u p.eta p.zeta p.epsilon hsg
    _ _ _ (by rw [hcode]; decide)) hcode
  exact h

theorem receiverMaterialCell_det_ne_zero
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) (i : Fin 8) :
    planeCross (receiverMaterialCell p i 1-receiverMaterialCell p i 0)
      (receiverMaterialCell p i 2-receiverMaterialCell p i 0) ≠ 0 := by
  have h := receiverMaterialCell_physical_positive hsg i
  rw [receiverSimilarityPoint_det] at h
  intro hz
  rw [hz,mul_zero] at h
  exact (lt_irrefl 0) h

def receiverSharpMaterialGradient (p : Parameters) (i : Fin 8) : E 2 :=
  realTriangleNodalGradient (receiverMaterialCell p i)
    (fun j => receiverSharpVertexValue p (receiverMaterialLabel (receiverFaces i j)))

def receiverSharpMaterialEnergy (p : Parameters) : ℝ :=
  ∑ i : Fin 8, (|receiverDet p.u p.eta p.zeta i|/2)*
    ‖receiverSharpMaterialGradient p i‖^2

/-- Exact singular-parameter formula for the actual physical trial
energy. Neither alpha nor epsilon occurs on the right side. -/
theorem receiverSharpTrial_energy_material (hk : 0 < k)
    (hp : Positive alpha p)
    (hsg : FullSigns alpha p.u p.eta p.zeta p.epsilon) :
    matchedEnergy (receiverSharpTrial hk hsg) (receiverSharpTrial hk hsg)=
      receiverSharpMaterialEnergy p := by
  have ha : receiverMaterialRatio alpha p ≠ 0 := by
    unfold receiverMaterialRatio
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hp.epsilon_pos.ne' hp.u_pos.ne')
      (by linarith [hp.alpha_lt] : 1-alpha ≠ 0)) (by norm_num)
  simp only [matchedEnergy,real_inner_self_eq_norm_sq,receiverSharpMaterialEnergy]
  apply Finset.sum_congr rfl
  intro i hi
  let values : Fin 14 → ℝ := fun v => receiverSharpVertexValue p v-p.eta*alpha
  have hvalues (j : Fin 3) :
      receiverAffineCell hsg values i
        (receiverSimilarityPoint (receiverMaterialOffset alpha p) (receiverMaterialRatio alpha p)
          (receiverMaterialCell p i j))=
        values (receiverMaterialLabel (receiverFaces i j)) := by
    rw [receiverMaterialCell,← receiverMaterialVertex_placement,← receiverMaterialLabel_face]
    apply receiverAffineCell_vertex hsg values
    fin_cases i <;> fin_cases j <;> decide
  have htriangle : frameTriangle alpha p (receiverFrameIndex i)=
      realTriangle (fun j => receiverSimilarityPoint (receiverMaterialOffset alpha p)
        (receiverMaterialRatio alpha p) (receiverMaterialCell p i j)) := by
    have hvertices : (fun j : Fin 3 => ofPoint
        (frameVertices alpha p.u p.eta p.zeta p.epsilon
          (frameFaces (receiverFrameIndex i) j)))=
        (fun j => receiverSimilarityPoint (receiverMaterialOffset alpha p)
          (receiverMaterialRatio alpha p) (receiverMaterialCell p i j)) := by
      funext j
      rw [receiverMaterialCell,← receiverMaterialVertex_placement,← receiverMaterialLabel_face]
      rfl
    exact congrArg (fun v : Fin 3 → E 2 => convexHull ℝ (range v)) hvertices
  change (∫ z in frameTriangle alpha p (receiverFrameIndex i),
    ‖gradient (receiverAffineCell hsg values i) z‖^2)=_
  rw [htriangle,receiverSimilarityPoint_affine_energy _ ha _ _
    (receiverMaterialCell_det_ne_zero hsg i) _ hvalues]
  rw [receiverMaterialCell_det,realTriangleNodalGradient_sub_constant]
  rfl

end RitzPk.Completion.Planar
