import RitzPk.Completion.Geometry.ClearanceHierarchy
import RitzMain.Realization.ExactMarkedSimilarity

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open RitzMain.Geometry.AffineInterpolation Set Metric Filter
open scoped Classical Pointwise Topology

variable {d : ℕ}

namespace UniformClearance

/-- The actual nodal macro chart commutes with positive physical
similarity, as proved on its fixed full reference affine basis. -/
theorem macroReferenceMap_scaledTranslated
    (B : AffineBasis (Fin (d+1)) ℝ (E d)) (c : E d) (L : ℝ) (hL : 0<L) :
    macroReferenceMap (scaledTranslatedBasis B c L hL)=
      (physicalSectionScaleAffine c L).comp (macroReferenceMap B) := by
  apply AffineMap.ext_on (chainBasis (Equiv.refl (Fin d))).tot
  rintro x ⟨i,rfl⟩
  simp only [AffineMap.comp_apply,chainBasis_apply,macroReferenceMap_chainVertex,
    scaledTranslatedBasis_apply,physicalSectionScaleAffine_apply,physicalSectionScale]

/-- All faces of the actual new macro grid are literal similarity
images of the corresponding fixed-grid faces at the same resolution. -/
theorem macroGridComplex_scaledTranslated
    (B : AffineBasis (Fin (d+1)) ℝ (E d)) (c : E d) (L : ℝ) (hL : 0<L)
    (n : ℕ) (hn : 0<n) :
    macroGridComplex (scaledTranslatedBasis B c L hL) n hn=
      simplicialComplexAffineImage (macroGridComplex B n hn)
        (physicalSectionScaleAffine c L) (physicalSectionScale_injective c hL.ne') := by
  letI : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)
  ext t
  rw [macroGridComplex_mem_faces,simplicialComplexAffineImage_mem_faces]
  constructor
  · rintro ⟨s,hs,rfl⟩
    refine ⟨s.image (macroReferenceMap B),
      (macroGridComplex_mem_faces B n hn _).mpr ⟨s,hs,rfl⟩,?_⟩
    rw [macroReferenceMap_scaledTranslated,Finset.image_image] <;> rfl
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨s,hs,rfl⟩ := (macroGridComplex_mem_faces B n hn u).mp hu
    refine ⟨s,hs,?_⟩
    rw [Finset.image_image,macroReferenceMap_scaledTranslated] <;> rfl

theorem enclosingDyadicGrid_scaledTranslated
    (B : AffineBasis (Fin (d+1)) ℝ (E d)) (c : E d) (L : ℝ) (hL : 0<L)
    (m : ℕ) :
    enclosingDyadicGrid (scaledTranslatedBasis B c L hL) m=
      simplicialComplexAffineImage (enclosingDyadicGrid B m)
        (physicalSectionScaleAffine c L) (physicalSectionScale_injective c hL.ne') :=
  macroGridComplex_scaledTranslated B c L hL (dyadicResolution m) (dyadicResolution_pos m)

/-- Genuine physical diameter scales by L and the full-cell inradius
ratio is unchanged. The shape constant is therefore independent of the
enclosing dilation and translation. -/
theorem enclosingDyadicGrid_scaled_bounds (hd : 0<d)
    (B : AffineBasis (Fin (d+1)) ℝ (E d)) (c : E d) (L : ℝ) (hL : 0<L)
    {a b κ : ℝ}
    (hgrid : ∀ m, fullFacePhysicalDiamBounds (enclosingDyadicGrid B m)
      (a*dyadic m) (b*dyadic m) ∧
      fullFacePhysicalShapeBound d (enclosingDyadicGrid B m) κ) :
    ∀ m, fullFacePhysicalDiamBounds
      (enclosingDyadicGrid (scaledTranslatedBasis B c L hL) m)
      ((L*a)*dyadic m) ((L*b)*dyadic m) ∧
      fullFacePhysicalShapeBound d
        (enclosingDyadicGrid (scaledTranslatedBasis B c L hL) m) κ := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+1 := ⟨d-1,by omega⟩
  intro m
  have he := enclosingDyadicGrid_scaledTranslated B c L hL m
  change enclosingDyadicGrid (scaledTranslatedBasis B c L hL) m=
    physicalPlacedStageComplex (enclosingDyadicGrid B m) c L hL at he
  rw [he]
  simpa only [mul_assoc] using physicalPlacedStageComplex_fullFace_bounds
    (enclosingDyadicGrid B m) c L hL (hgrid m).1 (hgrid m).2

/-- Enclosure uses only a positive dilation of one already fixed basis.
Unlike an unrestricted enclosing-simplex choice, this preserves the
preselected grid's shape class before the bounded set is introduced. -/
theorem exists_dilation_enclosing
    (B : AffineBasis (Fin (d+1)) ℝ (E d))
    (h0 : (0 : E d) ∈ interior (affineBasisHull B))
    (S : Set (E d)) (hS : Bornology.IsBounded S) :
    ∃ (L : ℝ) (hL : 0<L),
      S ⊆ interior (affineBasisHull (scaledTranslatedBasis B (0 : E d) L hL)) := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds h0)
  obtain ⟨M,hM⟩ := (isBounded_iff_subset_ball (0 : E d)).mp hS
  let L := (|M|+1)/r
  have hL : 0<L := by dsimp only [L]; positivity
  let b := scaledTranslatedBasis B (0 : E d) L hL
  have hRange : range b=L • range B := by
    ext x
    simp only [mem_range,b,scaledTranslatedBasis_apply,zero_add,mem_smul_set]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨B i,⟨i,rfl⟩,rfl⟩
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
  have hHull : affineBasisHull b=L • affineBasisHull B := by
    rw [affineBasisHull,hRange,convexHull_smul]
    rfl
  refine ⟨L,hL,?_⟩
  intro x hx
  change x ∈ interior (affineBasisHull b)
  rw [hHull,interior_smul₀ hL.ne']
  refine ⟨L⁻¹ • x,hball ?_,smul_inv_smul₀ hL.ne' x⟩
  have hxM : ‖x‖<M := by simpa only [mem_ball,dist_zero_right] using hM hx
  rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL),
    inv_mul_eq_div,div_lt_iff₀ hL]
  have hLR : r*L=|M|+1 := by
    dsimp only [L]
    rw [mul_div_cancel₀ _ hr.ne']
  linarith [le_abs_self M]

end UniformClearance

/-- One positive physical shape constant is fixed from the dimension
before every bounded nonempty open domain. The output is the original
actual clearance hierarchy, with that exact shape field. -/
theorem uniform_clearance_hierarchy_exists (hd : 0<d) :
    ∃ κ : ℝ, 0<κ ∧ ∀ Ω : TopologicalSpace.Opens (E d),
      Bornology.IsBounded (Ω : Set (E d)) → (Ω : Set (E d)).Nonempty →
      ∃ Q : DyadicClearanceHierarchy Ω, Q.shape=κ := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨B0⟩ : Nonempty (AffineBasis (Fin (d+1)) ℝ (E d)) :=
    AffineBasis.exists_affineBasis_of_finiteDimensional (by simp [E])
  let c := centeredMacroBasis B0
  have hc : (0 : E d) ∈ interior (affineBasisHull c) :=
    zero_mem_interior_centeredMacroBasis B0
  obtain ⟨a0,b0,κ,ha0,hb0,hκ,hgrid0⟩ := exists_enclosingDyadicGrid_physical_bounds c
  refine ⟨κ,hκ,?_⟩
  intro Ω hΩ hne
  obtain ⟨R,hR,hcover⟩ := UniformClearance.exists_dilation_enclosing c hc
    (Ω : Set (E d)) hΩ
  let B := scaledTranslatedBasis c (0 : E d) R hR
  let a := R*a0
  let b := R*b0
  have ha : 0<a := mul_pos hR ha0
  have hb : 0<b := mul_pos hR hb0
  have hgrid : ∀ m, fullFacePhysicalDiamBounds (enclosingDyadicGrid B m)
      (a*dyadic m) (b*dyadic m) ∧
      fullFacePhysicalShapeBound d (enclosingDyadicGrid B m) κ :=
    UniformClearance.enclosingDyadicGrid_scaled_bounds hd c (0 : E d) R hR hgrid0
  let a' : ℝ := min a (b/(2*(b+1)))
  have ha' : 0<a' := lt_min ha (div_pos hb (by linarith))
  obtain ⟨L,hL,hmax,_⟩ := dyadic_envelope_clock ha' hb
  have hcoreSkip : (b+1)*dyadic L<1 := by
    have hsmall := hmax.trans (min_le_right a (b/(2*(b+1))))
    have hmul := (le_div_iff₀ (by linarith : 0<2*(b+1))).mp hsmall
    have hhalf : (b+1)*dyadic L≤1/2 := by
      apply (mul_le_mul_iff_right₀ hb).mp
      nlinarith [hmul]
    linarith
  have hfront := bounded_open_frontier_nonempty hd Ω hΩ hne
  obtain ⟨δ,hδ,hcores⟩ := small_deepInterior_nonempty hfront hne
  have ht : Tendsto (fun m => (b+1)*dyadic m) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul (b+1)
  obtain ⟨start,hstart⟩ := eventually_atTop.mp (ht.eventually (Iio_mem_nhds hδ))
  refine ⟨{
    dimension_pos := hd
    bounded := hΩ
    nonempty := hne
    enclosing := B
    covers := fun x hx => interior_subset (hcover hx)
    a := a'
    b := b
    shape := κ
    a_pos := ha'
    b_pos := hb
    shape_pos := hκ
    gridDiameter := ?_
    gridShape := fun m => (hgrid m).2
    start := start
    skip := L
    skip_pos := hL
    skipMaximum := hmax
    skipCore := hcoreSkip
    coreNonempty := ?_ },rfl⟩
  · intro m s hs hcard
    have h := (hgrid m).1 s hs hcard
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left a (b/(2*(b+1))))
      (dyadic_pos m).le).trans h.1,h.2⟩
  · intro n
    exact hcores _ (hstart _ (Nat.le_add_right _ _))

end RitzPk.Completion.Geometry
