import RitzPk.Completion.Public.PersistentSeedBank

/-!
# Returning a fitted affine filling to the current reference simplex

Only the inverse of the affine representative is used to build the
reference triangulation. The earlier physical functions may be nonaffine.
The closed-cell constant of the actual stage controls the entire affine
representative, independently of the current cell diameter.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving.Back
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Geometry Geometry.PersistentFixed
open Geometry.PersistentFrozen Geometry.SuppliedFamily AvailableHost
open Set Metric MeasureTheory
open scoped Classical
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {M : MappedMesh Ω} {i : Fin M.n}
  (ha : M.WholeMapAffine i)

theorem extend {U : Set (E d)} (e : E d ≃ᵃ[ℝ] E d) (hu : (interior U).Nonempty)
    (C : ℝ) (h : ∀ x ∈ U, ∀ y ∈ U,
      dist x y / C ≤ dist (e x) (e y) ∧ dist (e x) (e y) ≤ C * dist x y) (x y : E d) :
    (1/C)*dist x y ≤ dist (e x) (e y) ∧ dist (e x) (e y) ≤ (1*C)*dist x y := by
  obtain ⟨c,hc⟩ := hu
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let t := r/(‖x-y‖+1)
  have hd : 0 < ‖x-y‖+1 := by positivity
  have ht : 0 < t := div_pos hr hd
  have hv : dist (t • (x-y)+c) c = t * dist x y := by
    rw [dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht,dist_eq_norm]
  have hmem : t • (x-y)+c ∈ U := by
    apply hball
    rw [mem_ball,hv,dist_eq_norm]
    change r/(‖x-y‖+1)*‖x-y‖ < r
    rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
    nlinarith
  have he : e (t • (x-y)+c) = t • (e x - e y) + e c := by
    have hxy : e.toAffineMap.linear (x-y) = e x - e y := e.toAffineMap.linearMap_vsub x y
    simpa only [vadd_eq_add,map_smul,hxy] using! e.toAffineMap.map_vadd c (t • (x-y))
  have hw : dist (e (t • (x-y)+c)) (e c) = t * dist (e x) (e y) := by
    rw [he,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht,dist_eq_norm]
  obtain ⟨h₁,h₂⟩ := h _ hmem _ (interior_subset hc)
  rw [hw,hv] at h₁ h₂
  constructor
  · apply (mul_le_mul_iff_right₀ ht).mp
    exact le_trans (le_of_eq (by ring)) h₁
  · apply (mul_le_mul_iff_right₀ ht).mp
    exact le_trans h₂ (le_of_eq (by ring))

abbrev back := (chartEquiv M i ha).symm

theorem bounds {L : ℝ} (h : ClosedCellBiLipschitz (M.T i) L) (x y : E d) :
    (1/L)*dist x y ≤ dist (back ha x) (back ha y) ∧
      dist (back ha x) (back ha y) ≤ (1*L)*dist x y := by
  refine extend _ (M.interiorsNonempty i) L ?_ x y
  intro u hu v hv
  obtain ⟨hl,hr⟩ := h.2 _ ((M.T i).mapsInverse hu) _ ((M.T i).mapsInverse hv)
  rw [(M.T i).rightInverse hu,(M.T i).rightInverse hv,chartEquiv_inverse M i ha hu,
    chartEquiv_inverse M i ha hv] at hl hr
  exact ⟨(div_le_iff₀ h.1).mpr (hr.trans_eq (mul_comm _ _)),
    ((div_le_iff₀ h.1).mp hl).trans_eq (mul_comm _ _)⟩

theorem image_closed : back ha '' (M.T i).cell = (M.T i).refCell := by
  rw [← chartEquiv_image M i ha,← Set.image_comp]
  have hh : back ha ∘ chartEquiv M i ha = id := funext (chartEquiv M i ha).symm_apply_apply
  rw [hh,image_id]

theorem image_open : back ha '' (hostOpen M i : Set (E d)) =
    (FixedHost.referenceOpen M i : Set (E d)) :=
  ((back ha).toContinuousAffineEquiv.toHomeomorph.image_interior _).trans
    (congrArg interior (image_closed ha))

def mesh (N : BoundaryFittedMesh (hostOpen M i)) : BoundaryFittedMesh (FixedHost.referenceOpen M i) :=
  Host.referenceAffineMeshOn (back ha) N (image_open ha)

theorem estimates [NeZero d] {L κ : ℝ} (h : ClosedCellBiLipschitz (M.T i) L)
    (N : BoundaryFittedMesh (hostOpen M i)) (hs : N.ShapeBound κ) :
    (1/L) * N.minDiameter ≤ (mesh ha N).minDiameter ∧ (mesh ha N).ShapeBound (L^2 * κ) :=
  scaled_affineMesh_bounds N (M.interiorsNonempty i) (back ha) one_pos h.1 (bounds ha h) hs

local instance (priority := high) : DecidableEq (E d) := fun x y => Classical.propDecidable (x=y)

theorem vertices :
    (basisCellVertices (physicalBasis M i ha)).image (back ha).toAffineMap =
      basisCellVertices (FixedChart.referenceBasis M i) := by
  apply Finset.coe_injective
  rw [Finset.coe_image,coe_basisCellVertices,coe_basisCellVertices,← Set.range_comp]
  apply congrArg Set.range
  funext v
  exact (chartEquiv M i ha).symm_apply_apply (M.vertices i v)

theorem boundary (N : BoundaryFittedMesh (hostOpen M i))
    (hN : simplexBoundaryComplex (physicalBasis M i ha) ≤ N.complex) :
    simplexBoundaryComplex (FixedChart.referenceBasis M i) ≤ (mesh ha N).complex := by
  let e := back ha
  have hv := vertices ha
  intro t ht
  let s := t.image e.symm.toAffineMap
  have hback : s.image e.toAffineMap = t := by
    dsimp only [s]
    rw [Finset.image_image]
    have heq : (e.toAffineMap : E d → E d) ∘ e.symm.toAffineMap = id := by
      funext x
      exact e.apply_symm_apply x
    rw [heq,Finset.image_id]
  have hsV : s ⊆ basisCellVertices (physicalBasis M i ha) := by
    apply (Finset.image_subset_image_iff (show Function.Injective e.toAffineMap from e.injective)).mp
    rw [hback,hv]
    exact ht.2.1
  have hsneq : s ≠ basisCellVertices (physicalBasis M i ha) := by
    intro hs
    apply ht.2.2
    rw [← hback,hs,hv]
  have hs : s ∈ (simplexBoundaryComplex (physicalBasis M i ha)).faces :=
    ⟨ht.1.image e.symm,hsV,hsneq⟩
  rw [← hback]
  exact simplicialComplexAffineImage_image_face N.complex e.toAffineMap e.injective (hN hs)

end RitzPk.Completion.Public.RegularPhysical.Moving.Back
