import RitzMain.Analysis.BarycentricStiffness
import RitzMain.Geometry.MacroGridComplex
import RitzMain.Geometry.ReferenceSimplexInradius
import RitzMain.Geometry.PhysicalInradius

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.AffineSimplexNormalization
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.AffineInterpolation
open Set Metric
open scoped Classical

variable {d : ℕ}

/-- The ordered chain simplex, transported to the actual Euclidean norm.
Its vertices and their order depend on d alone. -/
def referenceBasis (d : ℕ) : AffineBasis (Fin (d+1)) ℝ (E d) :=
  affineEquivImageBasis (chainBasis (Equiv.refl (Fin d)))
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toAffineEquiv

/-- The explicit affine equivalence between two full physical bases. -/
def basisEquiv (q b : AffineBasis (Fin (d+1)) ℝ (E d)) : E d ≃ᵃ[ℝ] E d :=
  (macroReferenceEquiv q).symm.trans (macroReferenceEquiv b)

@[simp] theorem basisEquiv_vertex (q b : AffineBasis (Fin (d+1)) ℝ (E d))
    (i : Fin (d+1)) : basisEquiv q b (q i) = b i := by
  change macroReferenceEquiv b ((macroReferenceEquiv q).symm (q i)) = b i
  simp only [macroReferenceEquiv_symm_apply,
    macroReferenceInverse_vertex, macroReferenceEquiv_apply, macroReferenceMap_chainVertex]

theorem basisEquiv_image (q b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    basisEquiv q b '' affineBasisHull q = affineBasisHull b := by
  change (basisEquiv q b).toAffineMap '' convexHull ℝ (range q) =
    convexHull ℝ (range b)
  rw [(basisEquiv q b).toAffineMap.image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,(basisEquiv_vertex q b i).symm⟩
  · rintro ⟨i,rfl⟩
    exact ⟨q i,mem_range_self i,basisEquiv_vertex q b i⟩

/-- A genuine ball in the source bounds every distance of an affine map,
including pairs outside that source set. This uses linearity of differences,
not an assumed operator-norm bound or a pre-normalized chart. -/
theorem radius_mul_dist_le (a : E d →ᵃ[ℝ] E d) {S T : Set (E d)}
    {c : E d} {r : ℝ} (hr : 0 < r) (hball : closedBall c r ⊆ S)
    (hmap : MapsTo a S T) (hT : Bornology.IsBounded T) (x y : E d) :
    r * dist (a x) (a y) ≤ Metric.diam T * dist x y := by
  by_cases hxy : x = y
  · subst y
    simp only [dist_self,mul_zero,le_refl]
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  let t : ℝ := r / dist x y
  have ht : 0 < t := div_pos hr hdist
  let z : E d := t • (x-y)+c
  have hz : z ∈ closedBall c r := by
    rw [mem_closedBall,dist_eq_norm]
    have hsub : z-c = t • (x-y) := by dsimp only [z]; abel
    rw [hsub,norm_smul,Real.norm_eq_abs,abs_of_pos ht,← dist_eq_norm]
    dsimp only [t]
    rw [div_mul_cancel₀ _ hdist.ne']
  have hlinear : a.linear (x-y) = a x-a y := by
    simpa only [vsub_eq_sub] using a.linearMap_vsub x y
  have haz : a z = t • (a x-a y)+a c := by
    simpa only [z,vadd_eq_add,map_smul,hlinear] using a.map_vadd c (t • (x-y))
  have hscaled : dist (a z) (a c) = t * dist (a x) (a y) := by
    rw [dist_eq_norm,haz,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos ht,← dist_eq_norm]
  have hb : t * dist (a x) (a y) ≤ Metric.diam T := by
    rw [← hscaled]
    exact Metric.dist_le_diam_of_mem hT (hmap (hball hz))
      (hmap (hball (mem_closedBall_self hr.le)))
  have hb' : (r * dist (a x) (a y)) / dist x y ≤ Metric.diam T := by
    simpa only [t,div_mul_eq_mul_div] using hb
  exact (div_le_iff₀ hdist).mp hb'

/-- Physical shape gives an actual half-inradius-scale ball. This chooses
a radius strictly below the supremum and hence does not assume an inball
center or attainment of the physical inradius. -/
theorem physical_ball_of_shape (hd : 0 < d)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) {κ : ℝ} (hκ : 0 < κ)
    (hin : 0 < physicalInradius (affineBasisHull b))
    (hshape : Metric.diam (affineBasisHull b) / physicalInradius (affineBasisHull b) ≤ κ) :
    0 < Metric.diam (affineBasisHull b) ∧
      ∃ c : E d, closedBall c (Metric.diam (affineBasisHull b)/(2*κ)) ⊆
        affineBasisHull b := by
  letI : NeZero d := ⟨hd.ne'⟩
  have hb := (affineBasisHull_isCompact b).isBounded
  have hne : (affineBasisHull b).Nonempty :=
    (affineBasisHull_interior_nonempty b).mono interior_subset
  have hhalf := physicalInradius_le_half_diam hne hb
  have hH : 0 < Metric.diam (affineBasisHull b) := by linarith
  have hbound : Metric.diam (affineBasisHull b) ≤
      κ * physicalInradius (affineBasisHull b) := (div_le_iff₀ hin).mp hshape
  have hsmall : Metric.diam (affineBasisHull b)/(2*κ) <
      physicalInradius (affineBasisHull b) := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*κ)).mpr
    nlinarith [mul_pos hκ hin]
  obtain ⟨r,⟨_,c,hball⟩,hr⟩ :=
    (lt_csSup_iff (inscribedRadii_bddAbove hb) (inscribedRadii_nonempty hne)).mp hsmall
  exact ⟨hH,c,(closedBall_subset_closedBall hr.le).trans hball⟩

/-- One constant precedes every physical simplex satisfying the shape
bound. The actual equivalence maps the whole fixed reference hull onto
the whole physical hull; the two bounds hold on all ambient pairs. -/
theorem exists_uniform_normalization (hd : 0 < d)
    (q : AffineBasis (Fin (d+1)) ℝ (E d)) (κ : ℝ) (hκ : 0 < κ) :
    ∃ L : ℝ, 0 < L ∧ ∀ b : AffineBasis (Fin (d+1)) ℝ (E d),
      0 < physicalInradius (affineBasisHull b) →
      Metric.diam (affineBasisHull b) / physicalInradius (affineBasisHull b) ≤ κ →
      ∀ x y : E d,
        (Metric.diam (affineBasisHull b)/L)*dist x y ≤
          dist (basisEquiv q b x) (basisEquiv q b y) ∧
        dist (basisEquiv q b x) (basisEquiv q b y) ≤
          L*Metric.diam (affineBasisHull b)*dist x y := by
  obtain ⟨r,hr,hball⟩ := exists_centroid_inscribed_closedBall q
  let D : ℝ := Metric.diam (affineBasisHull q)
  let L : ℝ := 1+r⁻¹+2*κ*D
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hL : 0 < L := by dsimp only [L]; positivity
  have hinv : r⁻¹ ≤ L := by
    have hprod : 0 ≤ 2*κ*D := by positivity
    dsimp only [L]
    linarith
  have hshapeL : 2*κ*D ≤ L := by
    have hir : 0 < r⁻¹ := inv_pos.mpr hr
    dsimp only [L]
    linarith
  refine ⟨L,hL,?_⟩
  intro b hrad hshape x y
  obtain ⟨hH,c,hphysball⟩ := physical_ball_of_shape hd b hκ hrad hshape
  let H : ℝ := Metric.diam (affineBasisHull b)
  let e := basisEquiv q b
  have hforward : MapsTo e (affineBasisHull q) (affineBasisHull b) := by
    intro z hz
    rw [← basisEquiv_image q b]
    exact ⟨z,hz,rfl⟩
  have hinverse : MapsTo e.symm (affineBasisHull b) (affineBasisHull q) := by
    intro z hz
    rw [← basisEquiv_image q b] at hz
    obtain ⟨w,hw,rfl⟩ := hz
    simpa only [e,AffineEquiv.symm_apply_apply] using hw
  have hupper : r * dist (e x) (e y) ≤ H * dist x y :=
    radius_mul_dist_le e.toAffineMap hr hball hforward
      (affineBasisHull_isCompact b).isBounded x y
  have hlower : (H/(2*κ))*dist x y ≤ D*dist (e x) (e y) := by
    simpa only [AffineEquiv.coe_toAffineMap, AffineEquiv.symm_apply_apply] using
      radius_mul_dist_le e.symm.toAffineMap (div_pos hH (by positivity))
        hphysball hinverse (affineBasisHull_isCompact q).isBounded (e x) (e y)
  have hscaledLower : H*dist x y ≤ (2*κ*D)*dist (e x) (e y) := by
    calc
      H*dist x y = (2*κ)*((H/(2*κ))*dist x y) := by field_simp [hκ.ne'] <;> ring
      _ ≤ (2*κ)*(D*dist (e x) (e y)) :=
        mul_le_mul_of_nonneg_left hlower (by positivity)
      _ = (2*κ*D)*dist (e x) (e y) := by ring
  have hscaledL : H*dist x y ≤ L*dist (e x) (e y) :=
    hscaledLower.trans (mul_le_mul_of_nonneg_right hshapeL dist_nonneg)
  constructor
  · calc
      (H/L)*dist x y = (H*dist x y)/L := by ring
      _ ≤ (L*dist (e x) (e y))/L := div_le_div_of_nonneg_right hscaledL hL.le
      _ = dist (e x) (e y) := by field_simp [hL.ne']
  · calc
      dist (e x) (e y) ≤ (H*dist x y)/r :=
        (le_div_iff₀ hr).mpr (by simpa only [mul_comm] using hupper)
      _ = r⁻¹*H*dist x y := by ring
      _ ≤ L*H*dist x y := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hinv hH.le) dist_nonneg

end RitzPk.Completion.AffineSimplexNormalization
