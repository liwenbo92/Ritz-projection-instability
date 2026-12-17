import RitzPk.Completion.Geometry.HostOpenGeometry
import RitzMain.Realization.CutSimilarityCovariance
import RitzMain.Geometry.InteriorSimplexHost

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry.SmoothCut Set Metric
open scoped Topology

variable {d : ℕ}

/-- A homothety about the specified interior point, as an actual affine
equivalence. Translation is part of the prescribed map. -/
def innerHomothety (p : E d) (δ : ℝ) (hδ : 0 < δ) : E d ≃ᵃ[ℝ] E d :=
  cutPhysicalSimilarity ((1-δ) • p) δ hδ

@[simp] theorem innerHomothety_apply (p : E d) (δ : ℝ) (hδ : 0 < δ)
    (x : E d) : innerHomothety p δ hδ x = p + δ • (x-p) := by
  rw [innerHomothety,cutPhysicalSimilarity_apply]
  simp only [sub_smul,one_smul,smul_sub]
  abel

theorem innerHomothety_dist (p : E d) (δ : ℝ) (hδ : 0 < δ)
    (x y : E d) :
    dist (innerHomothety p δ hδ x) (innerHomothety p δ hδ y) = δ*dist x y := by
  rw [innerHomothety_apply,innerHomothety_apply,dist_eq_norm,dist_eq_norm]
  have he : (p+δ • (x-p))-(p+δ • (y-p))=δ • (x-y) := by
    simp only [smul_sub]
    abel
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]

/-- The complete contracted reference simplex is inside the original
open simplex. The statement uses the actual homothety, not an assigned
geometric radius. -/
theorem innerHomothety_inside (H : NormalizedHost d)
    {p : E d} (hp : p ∈ interior H.chart.refCell)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    innerHomothety p δ hδ '' H.chart.refCell ⊆ interior H.chart.refCell := by
  have hconv : Convex ℝ H.chart.refCell := by
    rw [H.refSimplex]
    exact convex_convexHull ℝ _
  intro y hy
  obtain ⟨x,hx,rfl⟩ := hy
  have hh := hconv.combo_interior_self_mem_interior hp hx
    (show 0 < 1-δ by linarith) hδ.le (by ring : (1-δ)+δ=1)
  simpa only [innerHomothety,cutPhysicalSimilarity_apply] using hh

section AffineCore
variable (H : NormalizedHost d)
variable (hQ : (H.refDomain : Set (E d))=interior H.chart.refCell)
variable (hF : MapsTo H.chart.forward (interior H.chart.refCell)
  (interior H.chart.cell))
variable (A : E d ≃ᵃ[ℝ] E d)
variable (hA : A '' H.chart.refCell ⊆ interior H.chart.refCell)

def affineCoreDomain : TopologicalSpace.Opens (E d) :=
  ⟨H.chart.forward '' (A '' (H.refDomain : Set (E d))),
    open_forward_image H.chart hF
      (A.toHomeomorphOfFiniteDimensional.isOpenMap _ H.refDomain.isOpen)
      (Set.image_mono (by rw [hQ]; exact interior_subset) |>.trans hA)⟩

/-- The nonlinear functions are composed with A exactly once. The new
reference carrier is literally the old carrier, not a fresh simplex. -/
def affineCoreCell : MappedCell d where
  cell := H.chart.forward '' (A '' H.chart.refCell)
  compactCell := ((chart_ref_compact H.chart).image
    A.toAffineMap.continuous_of_finiteDimensional).image_of_continuousOn
      (H.chart.forwardCont.mono (hA.trans interior_subset))
  refCell := H.chart.refCell
  boundedRef := H.chart.boundedRef
  forward := H.chart.forward ∘ A
  inverse := A.symm ∘ H.chart.inverse
  mapsForward := fun x hx => ⟨A x,⟨x,hx,rfl⟩,rfl⟩
  mapsInverse := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    simpa only [Function.comp_apply,
      H.chart.leftInverse (interior_subset (hA ⟨x,hx,rfl⟩)),
      A.symm_apply_apply] using hx
  leftInverse := by
    intro x hx
    simp only [Function.comp_apply,
      H.chart.leftInverse (interior_subset (hA ⟨x,hx,rfl⟩)),A.symm_apply_apply]
  rightInverse := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    simp only [Function.comp_apply,
      H.chart.leftInverse (interior_subset (hA ⟨x,hx,rfl⟩)),A.symm_apply_apply]
  forwardCont := H.chart.forwardCont.comp
    A.toAffineMap.continuous_of_finiteDimensional.continuousOn
    (fun x hx => interior_subset (hA ⟨x,hx,rfl⟩))
  inverseCont := A.symm.toAffineMap.continuous_of_finiteDimensional.continuousOn.comp
    (H.chart.inverseCont.mono
      ((Set.image_mono (hA.trans interior_subset)).trans H.chart.mapsForward.image_subset))
    (mapsTo_univ _ _)
  inverseMeasurable := A.symm.toAffineMap.continuous_of_finiteDimensional.measurable.comp
    H.chart.inverseMeasurable

@[simp] theorem affineCoreCell_reference :
    (affineCoreCell H A hA).refCell=H.chart.refCell := rfl

@[simp] theorem affineCoreCell_forward :
    (affineCoreCell H A hA).forward=H.chart.forward ∘ A := rfl

@[simp] theorem affineCoreCell_inverse :
    (affineCoreCell H A hA).inverse=A.symm ∘ H.chart.inverse := rfl

theorem affineCoreCell_closure :
    (affineCoreCell H A hA).cell=
      closure (affineCoreDomain H hQ hF A hA : Set (E d)) := by
  change H.chart.forward '' (A '' H.chart.refCell)=
    closure (H.chart.forward '' (A '' (H.refDomain : Set (E d))))
  have he : A '' H.chart.refCell=closure (A '' (H.refDomain : Set (E d))) := by
    rw [H.refEq]
    exact A.toHomeomorphOfFiniteDimensional.image_closure _
  rw [he]
  exact image_closure H.chart (by rw [← he]; exact hA.trans interior_subset)

theorem affineCoreCell_interior :
    (affineCoreDomain H hQ hF A hA : Set (E d))=
      interior (affineCoreCell H A hA).cell := by
  change H.chart.forward '' (A '' (H.refDomain : Set (E d)))=
    interior (H.chart.forward '' (A '' H.chart.refCell))
  have hi : A '' interior H.chart.refCell = interior (A '' H.chart.refCell) := A.toHomeomorphOfFiniteDimensional.image_interior _
  rw [hQ,hi]
  exact image_interior_of_inside H.chart hF hA

theorem affineCore_mapsInterior :
    MapsTo (affineCoreCell H A hA).forward (H.refDomain : Set (E d))
      (affineCoreDomain H hQ hF A hA : Set (E d)) :=
  fun x hx => ⟨A x,⟨x,hx,rfl⟩,rfl⟩

theorem affineCore_mapsInverseInterior :
    MapsTo (affineCoreCell H A hA).inverse
      (affineCoreDomain H hQ hF A hA : Set (E d))
      (H.refDomain : Set (E d)) := by
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hxRef : x ∈ H.chart.refCell := by
    rw [H.refEq]
    exact subset_closure hx
  simpa only [affineCoreCell,Function.comp_apply,
    H.chart.leftInverse (interior_subset (hA ⟨x,hxRef,rfl⟩)),
    A.symm_apply_apply] using hx

include hF in
theorem affineCore_compact_inside
    (hU : (H.U : Set (E d))=interior H.chart.cell) :
    (affineCoreCell H A hA).cell ⊆ (H.U : Set (E d)) := by
  rw [hU]
  rintro _ ⟨x,hx,rfl⟩
  exact hF (hA hx)

end AffineCore

/-- Complete original normalized-host record for the contracted chart.
The scalar δ is fixed before a later canonical signal or mesh depth. -/
def contractedHost (H : NormalizedHost d)
    (hQ : (H.refDomain : Set (E d))=interior H.chart.refCell)
    (hF : MapsTo H.chart.forward (interior H.chart.refCell)
      (interior H.chart.cell))
    (p : E d) (hp : p ∈ interior H.chart.refCell)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) : NormalizedHost d where
  U := affineCoreDomain H hQ hF (innerHomothety p δ hδ)
    (innerHomothety_inside H hp hδ hδ1)
  refDomain := H.refDomain
  referenceMesh := H.referenceMesh
  chart := affineCoreCell H (innerHomothety p δ hδ)
    (innerHomothety_inside H hp hδ hδ1)
  refVertices := H.refVertices
  refIndependent := H.refIndependent
  refSimplex := H.refSimplex
  refEq := H.refEq
  physEq := affineCoreCell_closure H hQ hF _ _
  L := H.L/δ
  Lpos := div_pos H.Lpos hδ
  biLip := by
    intro x hx y hy
    have hxA := interior_subset (innerHomothety_inside H hp hδ hδ1 ⟨x,hx,rfl⟩)
    have hyA := interior_subset (innerHomothety_inside H hp hδ hδ1 ⟨y,hy,rfl⟩)
    have hb := H.biLip _ hxA _ hyA
    rw [innerHomothety_dist] at hb
    change dist x y/(H.L/δ) ≤
      dist (H.chart.forward (innerHomothety p δ hδ x))
        (H.chart.forward (innerHomothety p δ hδ y)) ∧ _
    constructor
    · calc
        dist x y/(H.L/δ)=(δ*dist x y)/H.L := by
          field_simp [H.Lpos.ne',hδ.ne']
        _ ≤ _ := hb.1
    · refine hb.2.trans ?_
      have hd0 : 0 ≤ dist x y := dist_nonneg
      have hcoef : H.L*δ ≤ H.L/δ := by
        apply (le_div_iff₀ hδ).mpr
        have hδsq : δ*δ ≤ 1 := by nlinarith
        simpa only [mul_assoc,mul_one] using
          mul_le_mul_of_nonneg_left hδsq H.Lpos.le
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcoef hd0

@[simp] theorem contractedHost_sameReference (H : NormalizedHost d) hQ hF
    (p : E d) hp (δ : ℝ) hδ hδ1 :
    (contractedHost H hQ hF p hp δ hδ hδ1).refDomain=H.refDomain := rfl

@[simp] theorem contractedHost_sameBoundary (H : NormalizedHost d) hQ hF
    (p : E d) hp (δ : ℝ) hδ hδ1 :
    (contractedHost H hQ hF p hp δ hδ hδ1).referenceMesh=H.referenceMesh := rfl

theorem contractedHost_metric_bound (H : NormalizedHost d) hQ hF
    (p : E d) hp (δ : ℝ) hδ hδ1 {L : ℝ} (hL : H.L≤L) :
    (contractedHost H hQ hF p hp δ hδ hδ1).L ≤ L/δ :=
  div_le_div_of_nonneg_right hL hδ.le

end RitzPk.Completion.Geometry.Host
