import RitzPk.Geometry.InteriorFacetPrisms
import RitzPk.Geometry.CoreMetrics

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped Classical
variable {m : ℕ} {ι : Type*}

/-- The centroid of the complete tangential basis is strictly in every
barycentric halfspace, including in the planar one-dimensional base. -/
theorem fullBasis_centroid_pos (A : AffineBasis (Fin (m+1)) ℝ (FacetBase m))
    (j : Fin (m+1)) :
    0 < A.coord j (Finset.univ.centroid ℝ A) := by
  have hne : (Finset.univ : Finset (Fin (m+1))).Nonempty := Finset.univ_nonempty
  have hsum := Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ hne
  have h := A.coord_apply_combination_of_mem (s := Finset.univ)
    (w := Finset.univ.centroidWeights ℝ) (Finset.mem_univ j) hsum
  change A.coord j (Finset.univ.centroid ℝ A) = Finset.univ.centroidWeights ℝ j at h
  rw [h,Finset.centroidWeights_apply]
  exact inv_pos.mpr (by exact_mod_cast Finset.card_pos.mpr hne)

/-- Any prescribed interior point of the common facet with strictly
positive facet barycentric coordinates gives the required open slab.
The full bases may be independently reindexed so their common vertices
appear in the same order. -/
theorem interiorFacetLink_of_shared_bases
    (Ω : TopologicalSpace.Opens (E (m+1))) (cells : ι → Set (E (m+1)))
    (i j : ι) (hij : i ≠ j)
    (B B' : AffineBasis (Option (Fin (m+1))) ℝ (E (m+1)))
    (hi : cells i = convexHull ℝ (range B))
    (hj : cells j = convexHull ℝ (range B'))
    (he : ∀ s, B (some s) = B' (some s))
    (hdisj : Disjoint (interior (cells i)) (interior (cells j)))
    (hcent : Finset.univ.centroid ℝ (fun s : Fin (m+1) => B (some s)) ∈ Ω) :
    InteriorFacetLink Ω cells i j := by
  let p : Fin (m+1) → E (m+1) := fun s => B (some s)
  have hp : AffineIndependent ℝ p := B.ind.comp_embedding ⟨Option.some, Option.some_injective _⟩
  let Q := orthogonalFacetChart p hp
  let C : FlatFacetChart m := ⟨Q.orthogonal,p 0⟩
  have hv (s : Fin (m+1)) : B (some s) = C.point (Q.tangential s) 0 := by
    change p s = p 0+Q.orthogonal (WithLp.toLp 2 (Q.tangential s,(0:ℝ)))
    rw [Q.vertex_offset]; abel
  have hv' (s : Fin (m+1)) : B' (some s) = C.point (Q.tangential s) 0 := (he s).symm.trans (hv s)
  let y := Finset.univ.centroid ℝ Q.tangential
  let L := facetParamAffine Q.orthogonal (p 0) 1
  have hL (z : FacetBase m) : L z = C.point z 0 := by
    rw [facetParamAffine_apply,facetParam]; simp [C,FlatFacetChart.point]
  have hcom : (L : FacetBase m → E (m+1)) ∘ Q.tangential = p := by
    funext s; exact (hL _).trans (hv s).symm
  have hcentroid : C.point y 0 = Finset.univ.centroid ℝ p := by
    rw [← hL,show y = Finset.univ.centroid ℝ Q.tangential from rfl,
      Finset.centroid_def,Finset.centroid_def]
    rw [Finset.univ.map_affineCombination _ _
      (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty) L,hcom]
  have hy : C.point y 0 ∈ Ω := hcentroid.symm ▸ hcent
  have hb : Disjoint (interior (convexHull ℝ (range B))) (interior (convexHull ℝ (range B'))) := by
    simpa only [hi,hj] using hdisj
  obtain ⟨D,U,δ,hyU,hδ,hm,hp',hΩ⟩ :=
    C.exists_two_sided_cylinder_of_matching_bases Q.tangential B B' hv hv' hb Ω y
      (fullBasis_centroid_pos Q.tangential) hy
  exact ⟨hij,D,U,δ,⟨y,hyU⟩,hδ,hi.symm ▸ hm,hj.symm ▸ hp',hΩ⟩

/-- Reversing a true shared-basis interface preserves the construction;
we do not assume directed graph reachability is symmetric for an
arbitrary relation. -/
theorem reflTransGen_of_symmetric_root {I : Type*} (R : I → I → Prop)
    (hs : Symmetric R) (root : I) (h : ∀ i, Relation.ReflTransGen R root i) :
    ∀ i j, Relation.ReflTransGen R i j := by
  have rev (i : I) (hi : Relation.ReflTransGen R root i) : Relation.ReflTransGen R i root := by
    induction hi with
    | refl => exact .refl
    | tail _ hstep ih => exact (Relation.ReflTransGen.single (hs hstep)).trans ih
  intro i j
  exact (rev i (h i)).trans (h j)

end RitzPk
