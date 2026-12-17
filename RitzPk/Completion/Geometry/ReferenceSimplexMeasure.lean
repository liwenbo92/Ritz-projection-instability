import RitzPk.Completion.Geometry.NormalizedReferenceMeasure
import RitzPk.Completion.Core.AffineSimplexNormalization
import RitzMain.Realization.CompactAffineTuples
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A genuine simplex ball from bounded diameter and positive measure

A fixed reference affine basis supplies a real contained ball. The affine
map from that fixed basis to an arbitrary reference simplex has uniformly
bounded linear norm when the target diameter is bounded. Haar measure of
its literal image gives a positive determinant lower bound. Compactness
of bounded linear maps with that determinant bound, paired with the unit
sphere, gives one lower norm bound. Transport of the fixed contained ball
then gives a true target ball and a true supremal inradius lower bound.

This argument requires no continuity of physicalInradius and no nonlinear
inverse-interior theorem. The constants precede every target simplex.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.NormalizedReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory
open RitzMain.Geometry.OrderedRefinement
open RitzMain.Geometry.AffineInterpolation
open AffineSimplexNormalization
open scoped BigOperators Classical

variable {d : ℕ}

/-- Reuse the standard determinant-continuity theorem; no continuity
of a choice of inverse matrices is postulated. -/
theorem continuous_linear_det (d : ℕ) :
    Continuous (fun A : E d →L[ℝ] E d => A.det) :=
  ContinuousLinearMap.continuous_det

/-- A determinant-separated bounded family of full linear maps has one
strictly positive lower norm bound, including the empty-family case. -/
theorem exists_uniform_linear_lower_of_norm_det (B c : ℝ) (hc : 0 < c) :
    ∃ m : ℝ, 0 < m ∧ ∀ A : E d →L[ℝ] E d,
      ‖A‖ ≤ B → c ≤ |A.det| → ∀ z : E d, m * ‖z‖ ≤ ‖A z‖ := by
  let K : Set (E d →L[ℝ] E d) := {A | ‖A‖ ≤ B ∧ c ≤ |A.det|}
  have hKclosed : IsClosed K :=
    (isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_linear_det d).abs)
  have hK : IsCompact K := by
    apply (isCompact_closedBall (0 : E d →L[ℝ] E d) B).of_isClosed_subset hKclosed
    intro A hA
    simpa only [mem_closedBall,dist_zero_right] using hA.1
  let W : Set (E d) := sphere 0 1
  let f : (E d →L[ℝ] E d) × E d → ℝ := fun q => ‖q.1 q.2‖
  have hf : Continuous f := (continuous_fst.clm_apply continuous_snd).norm
  have hpos (q : (E d →L[ℝ] E d) × E d) (hq : q ∈ K ×ˢ W) : 0 < f q := by
    have hdet : q.1.det ≠ 0 := by
      intro h
      have hbad := hq.1.2
      rw [h,abs_zero] at hbad
      exact (not_le_of_gt hc) hbad
    have hz : q.2 ≠ 0 := by
      intro h
      have hs : ‖q.2‖ = 1 := by simpa only [W,mem_sphere,dist_zero_right] using hq.2
      simp only [h,norm_zero] at hs
      norm_num at hs
    apply norm_pos_iff.mpr
    intro h
    apply hz
    apply (q.1.toLinearMap.equivOfDetNeZero hdet).injective
    change q.1 q.2 = q.1 0
    simpa only [map_zero] using h
  obtain ⟨m,hm,hminimum⟩ :
      ∃ m : ℝ, 0 < m ∧ ∀ q ∈ K ×ˢ W, m ≤ f q := by
    by_cases hne : (K ×ˢ W).Nonempty
    · obtain ⟨q,hq,hmin⟩ := (hK.prod (isCompact_sphere (0 : E d) 1)).exists_isMinOn
        hne hf.continuousOn
      exact ⟨f q,hpos q hq,fun q' hq' => hmin hq'⟩
    · exact ⟨1,zero_lt_one,fun q hq => (hne ⟨q,hq⟩).elim⟩
  refine ⟨m,hm,?_⟩
  intro A hA hdet z
  by_cases hz : z = 0
  · simp only [hz,norm_zero,mul_zero,map_zero,le_refl]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hu : ‖z‖⁻¹ • z ∈ W := by
    rw [show W = sphere (0 : E d) 1 from rfl,mem_sphere,dist_zero_right,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_cancel₀ hn.ne']
  have h := hminimum (A,‖z‖⁻¹ • z) ⟨⟨hA,hdet⟩,hu⟩
  change m ≤ ‖A (‖z‖⁻¹ • z)‖ at h
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
    ← div_eq_inv_mul] at h
  exact (le_div_iff₀ hn).mp h

/-- The affine map between the two actual bases, viewed with its true
continuous linear part. Translation does not change Haar measure. -/
theorem basisEquiv_measure (q b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    (referenceMeasure d).real (affineBasisHull b) =
      |((basisEquiv q b).linear.toContinuousLinearEquiv.toContinuousLinearMap).det| *
        (referenceMeasure d).real (affineBasisHull q) := by
  let e := basisEquiv q b
  let A : E d ≃L[ℝ] E d := e.linear.toContinuousLinearEquiv
  have he (x : E d) : e x = e 0 + A x := by
    have h := e.toAffineMap.map_vadd (0 : E d) x
    simpa only [vadd_eq_add,add_zero,A,add_comm] using! h
  have hi : e '' affineBasisHull q =
      (fun y : E d => e 0+y) '' (A '' affineBasisHull q) := by
    rw [image_image]
    congr 1
    exact funext he
  change ((referenceMeasure d) (affineBasisHull b)).toReal = _
  rw [← basisEquiv_image q b]
  change ((referenceMeasure d) (e '' affineBasisHull q)).toReal = _
  rw [hi,image_add_left,measure_preimage_add,
    (referenceMeasure d).addHaar_image_continuousLinearEquiv,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-- Both affine norm constants precede the target simplex. The lower
measure bound is on the actual full reference hull. -/
theorem exists_basisEquiv_bounds_of_diameter_measure
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (B v : ℝ)
    (hB : 0 < B) (hv : 0 < v) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧
      ∀ b : AffineBasis (Fin (d+1)) ℝ (E d),
        diam (affineBasisHull b) ≤ B →
        v ≤ (referenceMeasure d).real (affineBasisHull b) →
        ∀ x y : E d,
          m * dist x y ≤ dist (basisEquiv q b x) (basisEquiv q b y) ∧
          dist (basisEquiv q b x) (basisEquiv q b y) ≤ C * dist x y := by
  obtain ⟨r,hr,hball⟩ := exists_centroid_inscribed_closedBall q
  have hqPos : 0 < (referenceMeasure d).real (affineBasisHull q) :=
    ENNReal.toReal_pos
      ((isOpen_interior.measure_pos (referenceMeasure d)
        (affineBasisHull_interior_nonempty q)).trans_le (measure_mono interior_subset)).ne'
      (affineBasisHull_isCompact q).measure_lt_top.ne
  let C : ℝ := B / r
  let c : ℝ := v / (referenceMeasure d).real (affineBasisHull q)
  have hC : 0 < C := div_pos hB hr
  have hc : 0 < c := div_pos hv hqPos
  obtain ⟨m,hm,hLower⟩ := exists_uniform_linear_lower_of_norm_det (d := d) C c hc
  refine ⟨m,C,hm,hC,?_⟩
  intro b hdiam hmeasure x y
  let e := basisEquiv q b
  let A : E d ≃L[ℝ] E d := e.linear.toContinuousLinearEquiv
  have hmap : MapsTo e (affineBasisHull q) (affineBasisHull b) := by
    intro z hz
    rw [← basisEquiv_image q b]
    exact ⟨z,hz,rfl⟩
  have hdist (z w : E d) : dist (e z) (e w) ≤ C * dist z w := by
    have h := radius_mul_dist_le e.toAffineMap hr hball hmap
      (affineBasisHull_isCompact b).isBounded z w
    have h' := h.trans (mul_le_mul_of_nonneg_right hdiam dist_nonneg)
    calc
      _ ≤ (B * dist z w) / r :=
        (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using! h')
      _ = C * dist z w := by dsimp only [C]; ring
  have hdiff (z w : E d) : A (z-w) = e z-e w := by
    simpa only [A,vsub_eq_sub] using! e.toAffineMap.linearMap_vsub z w
  have hAnorm : ‖A.toContinuousLinearMap‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC.le
    intro z
    have h := hdist z 0
    simpa only [dist_eq_norm,sub_zero,← hdiff] using! h
  have hdet : c ≤ |A.toContinuousLinearMap.det| := by
    rw [basisEquiv_measure q b] at hmeasure
    exact (div_le_iff₀ hqPos).mpr (by simpa only [mul_comm] using! hmeasure)
  have hlow := hLower A.toContinuousLinearMap hAnorm hdet (x-y)
  change m * ‖x-y‖ ≤ ‖A (x-y)‖ at hlow
  rw [hdiff,← dist_eq_norm,← dist_eq_norm] at hlow
  exact ⟨hlow,hdist x y⟩

/-- A bounded-diameter, positive-measure reference simplex contains a
ball with one radius fixed before the simplex. This bounds the genuine
physicalInradius, not a declared reference radius. -/
theorem exists_uniform_inradius_of_diameter_measure (hd : 0 < d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (B v : ℝ)
    (hB : 0 < B) (hv : 0 < v) :
    ∃ r : ℝ, 0 < r ∧
      ∀ b : AffineBasis (Fin (d+1)) ℝ (E d),
        diam (affineBasisHull b) ≤ B →
        v ≤ (referenceMeasure d).real (affineBasisHull b) →
        r ≤ physicalInradius (affineBasisHull b) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  obtain ⟨rq,hrq,hball⟩ := exists_centroid_inscribed_closedBall q
  obtain ⟨m,C,hm,_hC,hbounds⟩ :=
    exists_basisEquiv_bounds_of_diameter_measure q B v hB hv
  refine ⟨m*rq,mul_pos hm hrq,?_⟩
  intro b hdiam hmeasure
  let e := basisEquiv q b
  let c := referenceCenter q
  have himage : closedBall (e c) (m*rq) ⊆ affineBasisHull b := by
    intro z hz
    let x := e.symm z
    have hxBall : x ∈ closedBall c rq := by
      rw [mem_closedBall]
      have hlower := (hbounds b hdiam hmeasure x c).1
      have hex : e x = z := e.apply_symm_apply z
      rw [hex] at hlower
      have hdist := hlower.trans hz
      exact (mul_le_mul_iff_right₀ hm).mp hdist
    rw [← basisEquiv_image q b]
    exact ⟨x,hball hxBall,e.apply_symm_apply z⟩
  exact le_physicalInradius_of_closedBall (affineBasisHull_isCompact b).isBounded
    (mul_pos hm hrq).le himage

end RitzPk.Completion.Geometry.NormalizedReference
