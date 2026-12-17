import RitzPk.Completion.Geometry.HostReferencePadding
import RitzMain.Geometry.InteriorSimplexHost

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement Set Metric
open scoped Classical

variable {d : ℕ} {Q : TopologicalSpace.Opens (E d)}
local instance (priority := high) decEqHostCoarse : DecidableEq (E d) := fun a b => Classical.propDecidable (a=b)

/-- The two contractions are fixed from the original reference simplex. -/
def coarseReferenceInner (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    E d ≃ᵃ[ℝ] E d :=
  innerHomothety (simplexHostCenter b) (1/4) (by norm_num)

def coarseReferenceOuter (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    E d ≃ᵃ[ℝ] E d :=
  innerHomothety (simplexHostCenter b) (1/2) (by norm_num)

def coarseReferenceInterior (b : AffineBasis (Fin (d+1)) ℝ (E d)) : Set (E d) :=
  coarseReferenceOuter b '' affineBasisHull b

theorem reference_closure_eq_basis_hull
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hQ : (Q:Set (E d))=interior (affineBasisHull b)) :
    closure (Q:Set (E d))=affineBasisHull b := by
  rw [hQ]
  apply subset_antisymm
  · exact closure_minimal interior_subset (affineBasisHull_isCompact b).isClosed
  · exact affineBasisHull_subset_closure_interior b

theorem reference_centroid_contraction_inside
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    {δ : ℝ} (hδ : 0<δ) (hδ1 : δ<1) :
    innerHomothety (simplexHostCenter b) δ hδ '' affineBasisHull b⊆
      interior (affineBasisHull b) := by
  rintro y ⟨x,hx,rfl⟩
  rw [innerHomothety_apply]
  have he : simplexHostCenter b+δ • (x-simplexHostCenter b)=
      (1-δ) • simplexHostCenter b+δ • x := by module
  rw [he]
  exact (convex_convexHull ℝ (range b)).combo_interior_self_mem_interior
    (simplexHostCenter_mem_interior b) hx (sub_pos.mpr hδ1) hδ.le
    (sub_add_cancel 1 δ)

theorem coarseReferenceInterior_compact
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    IsCompact (coarseReferenceInterior b) :=
  (affineBasisHull_isCompact b).image
    (coarseReferenceOuter b).toAffineMap.continuous_of_finiteDimensional

theorem coarseReferenceInterior_inside
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hQ : (Q:Set (E d))=interior (affineBasisHull b)) :
    coarseReferenceInterior b⊆(Q:Set (E d)) := by
  rw [hQ]
  exact reference_centroid_contraction_inside b (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1:ℝ)/2<1)

theorem coarseReferenceInterior_clearance
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hQ : (Q:Set (E d))=interior (affineBasisHull b)) :
    ∃ ε : ℝ, 0<ε ∧ cthickening ε (coarseReferenceInterior b)⊆(Q:Set (E d)) :=
  (coarseReferenceInterior_compact b).exists_cthickening_subset_open Q.isOpen
    (coarseReferenceInterior_inside b hQ)

/-- A complete central simplex and its entire closed vertex star are
constructed from the actual supplied outer mesh. The central face is
literally the twice-contracted original face. The final mesh retains
the original whole outer boundary trace, not just its point set. -/
theorem coarse_reference_mesh_exists (hd : 0<d)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (B : BoundaryFittedMesh Q)
    (hQ : (Q:Set (E d))=interior (affineBasisHull b)) :
    ∃ (R : BoundaryFittedMesh Q) (t₀ : simplicialTopCells B.complex)
      (t : simplicialTopCells R.complex),
      traceFaceSets R (frontier (Q:Set (E d)))=
        traceFaceSets B (frontier (Q:Set (E d))) ∧
      t.val=(t₀.val.image (coarseReferenceInner b).toAffineMap).image
        (coarseReferenceOuter b).toAffineMap ∧
      (∀ s : simplicialTopCells R.complex,
        ((s.val:Set (E d))∩(t.val:Set (E d))).Nonempty →
          simplicialTopCellHull R.complex s⊆coarseReferenceInterior b) := by
  let p := simplexHostCenter b
  let V : Finset (E d) := Finset.univ.image b
  have hV : (V:Set (E d))=range b := by
    ext x
    simp only [V,Finset.mem_coe,Finset.mem_image,Finset.mem_univ,true_and,mem_range]
  have hQV : (Q:Set (E d))=interior (convexHull ℝ (V:Set (E d))) := by
    rw [hV]
    exact hQ
  have hclosure := reference_closure_eq_basis_hull b hQ
  have hspace : B.complex.space=convexHull ℝ (V:Set (E d)) := by
    rw [B.carrier_eq,hclosure,hV]
    rfl
  have hp : p∈(Q:Set (E d)) := by
    rw [hQ]
    exact simplexHostCenter_mem_interior b
  obtain ⟨a₁,κ₁,ha₁,hκ₁,hfirst⟩ := reference_padding_exists hd b V B
    hspace hQV p hp (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1)
  obtain ⟨R₁,htrace₁,hfaces₁,hcases₁,hmetrics₁⟩ := hfirst B rfl
  obtain ⟨a₂,κ₂,ha₂,hκ₂,hsecond⟩ := reference_padding_exists hd b V B
    hspace hQV p hp (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2<1)
  obtain ⟨R,htrace,hfaces,hcases,hmetrics⟩ := hsecond R₁ htrace₁
  obtain ⟨t₀,ht₀⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover Q B.complex B.finite_faces B.carrier_eq hp)
  let s₁ := t₀.val.image (coarseReferenceInner b).toAffineMap
  have hs₁ : s₁∈R₁.complex.faces := hfaces₁ t₀.val t₀.property.1
  let s₂ := s₁.image (coarseReferenceOuter b).toAffineMap
  have hs₂ : s₂∈R.complex.faces := hfaces s₁ hs₁
  have hcard : s₂.card=d+1 := by
    dsimp only [s₂,s₁]
    rw [Finset.card_image_of_injective _ (show Function.Injective (coarseReferenceOuter b).toAffineMap from (coarseReferenceOuter b).injective),
      Finset.card_image_of_injective _ (show Function.Injective (coarseReferenceInner b).toAffineMap from (coarseReferenceInner b).injective)]
    exact t₀.property.2
  let t : simplicialTopCells R.complex := ⟨s₂,hs₂,hcard⟩
  have hcentral : (t.val:Set (E d))⊆coarseReferenceOuter b '' (Q:Set (E d)) := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
    refine ⟨coarseReferenceInner b z,?_,rfl⟩
    rw [hQ]
    apply reference_centroid_contraction_inside b (by norm_num : (0:ℝ)<1/4)
      (by norm_num : (1:ℝ)/4<1)
    refine ⟨z,?_,rfl⟩
    rw [← hclosure,← B.carrier_eq]
    exact B.complex.convexHull_subset_space t₀.property.1 (subset_convexHull ℝ _ hz)
  refine ⟨R,t₀,t,htrace,rfl,?_⟩
  intro s hs
  obtain ⟨v,hvs,hvt⟩ := hs
  rcases hcases s.val s.property.1 with hcore | hcollar
  · obtain ⟨r,hr,he⟩ := hcore
    change convexHull ℝ (s.val:Set (E d))⊆coarseReferenceInterior b
    rw [he,convexHull_finset_affineImage]
    apply Set.image_mono
    intro x hx
    rw [← hclosure,← R₁.carrier_eq]
    exact R₁.complex.convexHull_subset_space hr hx
  · exact False.elim (Set.disjoint_left.mp hcollar
      (subset_convexHull ℝ _ hvs) (hcentral hvt))

end RitzPk.Completion.Geometry.Host
