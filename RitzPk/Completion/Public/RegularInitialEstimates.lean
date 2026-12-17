import RitzPk.Completion.Public.RegularPowerRates

/-!
# From one-sided reconstruction estimates to all regular transport estimates

All maps act on the ambient Euclidean space. The estimates below use the
actual maxima and the actual transported cells. Monotonicity of the maxima
is not assumed. Only the forward residual is estimated by reconstruction.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal Classical

variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ} {R : FixedRealization Ω}
  {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} {G : RegularGeometryConstants}

namespace RegularResidual

/-- Simultaneous control on two maps implies comparison on the whole
ambient space. The first map, not the computational cell, parametrizes
both arguments of the residual difference. -/
theorem compare {f g u : E d → E d} (hs : Function.Surjective f)
    (hu : ∀ x, u (f x) = g x)
    (hf : ∀ x y, dist x y ≤ 2 * dist (f x) (f y))
    {v b : ℝ} (hb : 0 ≤ b)
    (vf : ∀ x, dist (f x) x ≤ v) (vg : ∀ x, dist (g x) x ≤ v)
    (lf : ∀ x y, dist (f x-x) (f y-y) ≤ b*dist x y)
    (lg : ∀ x y, dist (g x-x) (g y-y) ≤ b*dist x y) :
    (∀ x, dist (u x) x ≤ 2*v) ∧
      ∀ x y, dist (u x-x) (u y-y) ≤ 4*b*dist x y := by
  constructor
  · intro x
    obtain ⟨z,rfl⟩ := hs x
    rw [hu]
    calc
      _ ≤ dist (g z) z + dist z (f z) := dist_triangle _ _ _
      _ ≤ v+v := add_le_add (vg z) (by rw [dist_comm]; exact vf z)
      _ = _ := by ring
  · intro x y
    obtain ⟨z,rfl⟩ := hs x
    obtain ⟨w,rfl⟩ := hs y
    rw [hu,hu,show g z - f z = (g z-z)-(f z-z) by abel,
      show g w - f w = (g w-w)-(f w-w) by abel]
    calc
      _ ≤ dist (g z-z) (g w-w) + dist (f z-z) (f w-w) := dist_sub_sub_le _ _ _ _
      _ ≤ b*dist z w + b*dist z w := add_le_add (lg z w) (lf z w)
      _ ≤ b*(2*dist (f z) (f w)) + b*(2*dist (f z) (f w)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hf z w) hb)
          (mul_le_mul_of_nonneg_left (hf z w) hb)
      _ = _ := by ring

/-- A half-small displacement gives the needed bounds in both directions
without a differentiability assumption on the joining set. -/
theorem metric {f : E d → E d}
    (h : ∀ x y, dist (f x-x) (f y-y) ≤ (1/2:ℝ)*dist x y) (x y : E d) :
    dist x y ≤ 2 * dist (f x) (f y) ∧ dist (f x) (f y) ≤ (3/2:ℝ)*dist x y := by
  have h₁ : dist x y ≤ dist (f x) (f y) + dist (f x-x) (f y-y) := by
    calc
      _ = dist (f x-(f x-x)) (f y-(f y-y)) := by simp
      _ ≤ _ := dist_sub_sub_le _ _ _ _
  have h₂ : dist (f x) (f y) ≤ dist (f x-x) (f y-y) + dist x y := by
    calc
      _ = dist ((f x-x)-(-x)) ((f y-y)-(-y)) := by simp
      _ ≤ dist (f x-x) (f y-y) + dist (-x) (-y) := dist_sub_sub_le _ _ _ _
      _ = _ := by rw [dist_neg_neg]
  constructor <;> linarith only [h x y,h₁,h₂]

/-- Bound one pair of residuals at a common length. The coefficient
and the modulus argument are enlarged together. -/
theorem rescale {ω : ℝ → ℝ} (hw : ∀ t, 0 ≤ ω t) (hm : MonotoneOn ω (Ici 0))
    {A B t H : ℝ} (ha : 0 < A) (hb : 12*A ≤ B)
    (ht : 0 ≤ t) (hH : 0 ≤ H) (h : t ≤ 3*H) :
    A*t*ω (A*t) ≤ B*H*ω (B*H)/2 ∧ A*ω (A*t) ≤ B*ω (B*H)/4 := by
  have hc : 2*(A*t) ≤ B*H := by
    nlinarith only [mul_le_mul_of_nonneg_left h ha.le,
      mul_le_mul_of_nonneg_right hb hH, mul_nonneg ha.le hH]
  have he : 4*A ≤ B := by linarith only [ha,hb]
  have h₀ := mul_nonneg ha.le ht
  have h₁ : A*t ≤ B*H := by linarith only [hc,h₀]
  have hu : ω (A*t) ≤ ω (B*H) := hm (mem_Ici.mpr h₀)
    (mem_Ici.mpr (h₀.trans h₁)) h₁
  constructor
  · nlinarith only [mul_le_mul hc hu (hw _) (h₀.trans h₁)]
  · nlinarith only [mul_le_mul he hu (hw _) (by linarith only [ha,hb] : 0 ≤ B)]

end RegularResidual

/-- The original derivative modulus includes the scale term. Require a
small ambient displacement seminorm on the chosen starting tail and
forward estimates at every stage, including stage zero. -/
structure InitialReconstructionBounds
    (X : RegularTransportExtras R m k hd C ell Λ ν F) (A : ℝ) : Prop where
  positive : 0 < A
  small : ∀ J x y, dist ((X.initial J).forward x-x) ((X.initial J).forward y-y) ≤
    (1/2:ℝ)*dist x y
  value : ∀ J x, dist ((X.initial J).forward x) x ≤
    A*(X.mesh J).maxDiameter*oldDerivativeModulus R (A*(X.mesh J).maxDiameter)
  lip : ∀ J x y, dist ((X.initial J).forward x-x) ((X.initial J).forward y-y) ≤
    A*oldDerivativeModulus R (A*(X.mesh J).maxDiameter)*dist x y

namespace InitialReconstructionBounds
variable {X : RegularTransportExtras R m k hd C ell Λ ν F}
  {A B : ℝ} (H : InitialReconstructionBounds X A)

include H in
theorem forward_metric (i j : ℕ) (hij : i ≤ j) (x y : E d) :
    dist ((X.interstage i j hij).forward x) ((X.interstage i j hij).forward y) ≤
      3 * dist x y := by
  obtain ⟨s,rfl⟩ := (show Function.Surjective (X.initial i).forward from
    fun z => ⟨_,(X.initial i).forward_inverse z⟩) x
  obtain ⟨t,rfl⟩ := (show Function.Surjective (X.initial i).forward from
    fun z => ⟨_,(X.initial i).forward_inverse z⟩) y
  rw [← X.initialForwardCocycle i j hij,← X.initialForwardCocycle i j hij]
  linarith only [(RegularResidual.metric (H.small j) s t).2,
    (RegularResidual.metric (H.small i) s t).1]

include H in
theorem actual_maximum (geo : RegularTransportGeometry X) (i j : ℕ) (hij : i ≤ j) :
    (X.mesh j).maxDiameter ≤ 3*(X.mesh i).maxDiameter := by
  obtain ⟨S⟩ := geo.interstageSubdivision i j hij
  obtain ⟨r,hr⟩ := (X.mesh j).diameterValues_finite.isCompact.exists_isGreatest
    (X.mesh j).diameterValues_nonempty
  obtain ⟨a,ha⟩ := hr.1
  change sSup (X.mesh j).diameterValues ≤ _
  rw [hr.csSup_eq,← ha]
  have hp := (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (X.mesh i)).2
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  intro x hx y hy
  have hu := S.inverse_coordinates (X.interstage i j hij).inverse_forward a hx
  have hv := S.inverse_coordinates (X.interstage i j hij).inverse_forward a hy
  have h₁ := (dist_le_diam_of_mem ((X.mesh i).T (S.parent a)).compactCell.isBounded
    hu.1 hv.1).trans (Geometry.FixedChart.cell_diameter_bounds (X.mesh i) (S.parent a)).2
  have h₂ := H.forward_metric i j hij ((X.interstage i j hij).inverse x)
    ((X.interstage i j hij).inverse y)
  rw [(X.interstage i j hij).forward_inverse,(X.interstage i j hij).forward_inverse] at h₂
  exact h₂.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))

include H in
theorem rescaled (hm : MonotoneOn (oldDerivativeModulus R) (Ici 0)) (hb : 12*A ≤ B)
    (i j : ℕ) (hj : (X.mesh j).maxDiameter ≤ 3*(X.mesh i).maxDiameter) :
    (∀ x, dist ((X.initial j).forward x) x ≤
      B*(X.mesh i).maxDiameter*oldDerivativeModulus R (B*(X.mesh i).maxDiameter)/2) ∧
    ∀ x y, dist ((X.initial j).forward x-x) ((X.initial j).forward y-y) ≤
      (B*oldDerivativeModulus R (B*(X.mesh i).maxDiameter)/4)*dist x y := by
  have h := RegularResidual.rescale (volumeVariation_nonnegative R) hm H.positive hb
    (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (X.mesh j)).2.le
    (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (X.mesh i)).2.le hj
  exact ⟨fun x => (H.value j x).trans h.1,fun x y =>
    (H.lip j x y).trans (mul_le_mul_of_nonneg_right h.2 dist_nonneg)⟩

include H in
theorem between (geo : RegularTransportGeometry X)
    (hm : MonotoneOn (oldDerivativeModulus R) (Ici 0)) (hb : 12*A ≤ B) :
    InterstageModulusRates X (oldDerivativeModulus R) B := by
  have aux (i j : ℕ) (hij : i ≤ j) :=
    H.rescaled hm hb i j (H.actual_maximum geo i j hij)
  have hp : 0 < B := by linarith only [H.positive,hb]
  have hf (i j : ℕ) (hij : i ≤ j) := RegularResidual.compare
    (f := (X.initial i).forward) (g := (X.initial j).forward)
    (u := (X.interstage i j hij).forward)
    (fun x => ⟨_,(X.initial i).forward_inverse x⟩)
    (fun x => (X.initialForwardCocycle i j hij x).symm)
    (fun x y => (RegularResidual.metric (H.small i) x y).1)
    (div_nonneg (mul_nonneg hp.le (volumeVariation_nonnegative R
      (B*(X.mesh i).maxDiameter))) (by norm_num : (0:ℝ) ≤ 4))
    (aux i i le_rfl).1 (aux i j hij).1 (aux i i le_rfl).2 (aux i j hij).2
  have hi (i j : ℕ) (hij : i ≤ j) := RegularResidual.compare
    (f := (X.initial j).forward) (g := (X.initial i).forward)
    (u := (X.interstage i j hij).inverse)
    (fun x => ⟨_,(X.initial j).forward_inverse x⟩)
    (fun x => by rw [X.initialForwardCocycle i j hij,(X.interstage i j hij).inverse_forward])
    (fun x y => (RegularResidual.metric (H.small j) x y).1)
    (div_nonneg (mul_nonneg hp.le (volumeVariation_nonnegative R
      (B*(X.mesh i).maxDiameter))) (by norm_num : (0:ℝ) ≤ 4))
    (aux i j hij).1 (aux i i le_rfl).1 (aux i j hij).2 (aux i i le_rfl).2
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij x _
    linarith only [(hf i j hij).1 x]
  · intro i j hij x _ y _
    linarith only [(hf i j hij).2 x y]
  · intro i j hij x _
    linarith only [(hi i j hij).1 x]
  · intro i j hij x _ y _
    linarith only [(hi i j hij).2 x y]

include H in
theorem inverse (geo : RegularTransportGeometry X)
    (hm : MonotoneOn (oldDerivativeModulus R) (Ici 0)) (hb : 12*A ≤ B) (i : ℕ) :
    (∀ x, dist ((X.initial i).inverse x) x ≤
      B*(X.mesh i).maxDiameter*oldDerivativeModulus R (B*(X.mesh i).maxDiameter)) ∧
    ∀ x y, dist ((X.initial i).inverse x-x) ((X.initial i).inverse y-y) ≤
      B*oldDerivativeModulus R (B*(X.mesh i).maxDiameter)*dist x y := by
  have h := H.rescaled hm hb i i (H.actual_maximum geo i i le_rfl)
  have hp : 0 < B := by linarith only [H.positive,hb]
  have ht := (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (X.mesh i)).2
  have hw := volumeVariation_nonnegative R (B*(X.mesh i).maxDiameter)
  have hi := RegularResidual.compare (f := (X.initial i).forward) (g := id)
    (u := (X.initial i).inverse) (fun x => ⟨_,(X.initial i).forward_inverse x⟩)
    (X.initial i).inverse_forward (fun x y => (RegularResidual.metric (H.small i) x y).1)
    (div_nonneg (mul_nonneg hp.le hw) (by norm_num : (0:ℝ) ≤ 4))
    h.1 (fun x => by simp only [id_eq,dist_self]; positivity)
    h.2 (fun x y => by simp only [id_eq,sub_self,dist_self]; positivity)
  exact ⟨fun x => by linarith only [hi.1 x],fun x y => by linarith only [hi.2 x y]⟩

/-- The input geometry gives exact transported refinements. Produce
piecewise regularity on the actual children and all quantitative rates.
The source family, its spaces, and its transport operators are unchanged. -/
def direct (X : RegularTransportExtras R m k hd C ell Λ ν F)
    (hm : 1 ≤ m) (reg : ∀ i, RegularCellExtension (R.mesh.T i) 1)
    (N : NormalizedRegularMaps X.mesh m G) (geo : RegularTransportGeometry X)
    (H : InitialReconstructionBounds X A) (hb : 12*A ≤ G.transport)
    (hl : X.layer.constant ≤ G.layer) :
    DirectRegularFullExtras R m k hd C ell Λ ν F G := by
  have hmono := volumeVariation_monotone R le_rfl reg
  let stage (i : ℕ) : FixedRealization Ω := {
    mesh := X.mesh i
    faceToFace := (X.compatible i).1
    compatible := (X.compatible i).2.1
    boundaryFitted := (X.compatible i).2.2
    chartBound a := G.metric*diam ((X.mesh i).T a).cell+G.metric/diam ((X.mesh i).T a).cell
    chartBiLipschitz := Geometry.SuppliedFamily.closedCell_of_normalized
      (by omega : 0 < d) _ (N.metric i) }
  exact {
    toRegularTransportExtras := X
    initialPiecewiseC1 := by
      intro i a
      obtain ⟨T⟩ := geo.initialSubdivision i
      obtain ⟨_,_,hi⟩ := geo.initialBiLipschitz i
      exact T.pieces (R := R) (X.initial i).inverse_forward hi (X.regular i) hm a
    interstagePiecewiseCm := by
      intro i j hij a
      obtain ⟨T⟩ := geo.interstageSubdivision i j hij
      obtain ⟨_,_,hi⟩ := geo.interstageBiLipschitz i j hij
      exact T.pieces (R := stage i) (X.interstage i j hij).inverse_forward hi
        (X.regular j) le_rfl a
    modulus := oldDerivativeModulus R
    modulus_eq_original := rfl
    modulus_nonneg := volumeVariation_nonnegative R
    modulus_tends_zero := (volumeVariation_tends_zero R le_rfl reg).mono_left nhdsWithin_le_nhds
    rateConstant := A
    rateConstant_pos := H.positive
    valueRate := fun J _ x _ => H.value J x
    lipschitzRate := fun J _ x _ y _ => H.lip J x y
    normalized := N
    geometry := geo
    interstageRates := H.between geo hmono hb
    initialInverseValue := fun J x _ => (H.inverse geo hmono hb J).1 x
    initialInverseLipschitz := fun J x _ y _ => (H.inverse geo hmono hb J).2 x y
    rateConstant_le := by linarith only [H.positive,hb]
    layerConstant_le := hl }

end InitialReconstructionBounds
end RitzPk.Completion.Public
