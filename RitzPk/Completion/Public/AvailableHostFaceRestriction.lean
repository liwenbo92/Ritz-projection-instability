import RitzMain.Geometry.SimplexBoundaryComplex
import RitzMain.Analysis.L2WeakGradient
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Segment

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.AvailableHost
open RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar Set
open scoped Classical

variable {d : ℕ}

/-- Affine bijectivity on a convex set suffices to preserve an extreme
point. No global injectivity or affine inverse is required. -/
theorem affine_bijOn_extreme {S T : Set (E d)} (A : E d →ᵃ[ℝ] E d)
    (hS : Convex ℝ S) (hA : BijOn A S T) {p : E d}
    (hp : p ∈ Set.extremePoints ℝ S) : A p ∈ Set.extremePoints ℝ T := by
  refine ⟨hA.mapsTo hp.1,?_⟩
  intro x hx y hy hsegment
  obtain ⟨u,hu,rfl⟩ := hA.surjOn hx
  obtain ⟨v,hv,rfl⟩ := hA.surjOn hy
  rw [openSegment_eq_image_lineMap] at hsegment
  obtain ⟨t,ht,hpoint⟩ := hsegment
  let w := AffineMap.lineMap u v t
  have hw : w ∈ openSegment ℝ u v := lineMap_mem_openSegment ℝ u v ht
  have hwS : w ∈ S := hS.segment_subset hu hv (openSegment_subset_segment ℝ u v hw)
  have hAw : A w=A p := by
    change A (AffineMap.lineMap u v t)=A p
    rw [AffineMap.apply_lineMap]
    exact hpoint
  have hwp : w=p := hA.injOn hwS hp.1 hAw
  have hpseg : p ∈ openSegment ℝ u v := hwp ▸ hw
  exact congrArg A (hp.2 hu hv hpseg)

/-- An actual basis vertex remains extreme in any vertex face that
contains it, including a singleton face. -/
theorem basis_vertex_extreme_in_face (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (s : Finset (Fin (d+1))) (i : Fin (d+1)) (hi : i∈s) :
    b i ∈ Set.extremePoints ℝ (convexHull ℝ (b '' (s : Set (Fin (d+1))))) := by
  have he := (simplex_vertex_face_isExposed b ({i} : Set (Fin (d+1)))).isExtreme
  have hsingle : IsExtreme ℝ (convexHull ℝ (range b)) ({b i} : Set (E d)) := by
    simpa only [image_singleton,convexHull_singleton] using he
  have hsubset : convexHull ℝ (b '' (s : Set (Fin (d+1)))) ⊆ convexHull ℝ (range b) := by
    apply convexHull_mono
    rintro _ ⟨j,hj,rfl⟩
    exact mem_range_self j
  have hv : b i ∈ convexHull ℝ (b '' (s : Set (Fin (d+1)))) :=
    subset_convexHull ℝ _ ⟨i,hi,rfl⟩
  exact (hsingle.mono hsubset (by simpa only [singleton_subset_iff] using hv)).mem_extremePoints

/-- The image of each literal source vertex is a literal target vertex
of the identified face, not merely some point on its carrier. -/
theorem affine_face_vertex (b c : AffineBasis (Fin (d+1)) ℝ (E d))
    (s t : Finset (Fin (d+1))) (A : E d →ᵃ[ℝ] E d)
    (hA : BijOn A (convexHull ℝ (b '' (s : Set (Fin (d+1)))))
      (convexHull ℝ (c '' (t : Set (Fin (d+1))))))
    (i : Fin (d+1)) (hi : i∈s) : ∃ j∈t, A (b i)=c j := by
  have he := affine_bijOn_extreme A (convex_convexHull ℝ _) hA
    (basis_vertex_extreme_in_face b s i hi)
  obtain ⟨j,hj,heq⟩ := extremePoints_convexHull_subset he
  exact ⟨j,hj,heq.symm⟩

/-- Restriction of the SAME original affine map to every source vertex
subface is a BijOn onto a target vertex subface. Neither whole-face
subdivision nor ambient affine invertibility is inserted as a premise. -/
theorem affine_face_subface (b c : AffineBasis (Fin (d+1)) ℝ (E d))
    (s t : Finset (Fin (d+1))) (A : E d →ᵃ[ℝ] E d)
    (hA : BijOn A (convexHull ℝ (b '' (s : Set (Fin (d+1)))))
      (convexHull ℝ (c '' (t : Set (Fin (d+1))))))
    (sub : Finset (Fin (d+1))) (hsub : sub⊆s) :
    ∃ v : Finset (Fin (d+1)), v⊆t ∧
      BijOn A (convexHull ℝ (b '' (sub : Set (Fin (d+1)))))
        (convexHull ℝ (c '' (v : Set (Fin (d+1))))) := by
  let v := t.filter (fun j => ∃ i∈sub, A (b i)=c j)
  have hvt : v⊆t := Finset.filter_subset _ _
  have hvertices : A '' (b '' (sub : Set (Fin (d+1))))=
      c '' (v : Set (Fin (d+1))) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
      obtain ⟨j,hj,he⟩ := affine_face_vertex b c s t A hA i (hsub hi)
      exact ⟨j,Finset.mem_filter.mpr ⟨hj,i,hi,he⟩,he.symm⟩
    · rintro _ ⟨j,hj,rfl⟩
      obtain ⟨i,hi,he⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨b i,⟨i,hi,rfl⟩,he⟩
  have himage : A '' convexHull ℝ (b '' (sub : Set (Fin (d+1))))=
      convexHull ℝ (c '' (v : Set (Fin (d+1)))) := by
    rw [A.image_convexHull,hvertices]
  have hface : convexHull ℝ (b '' (sub : Set (Fin (d+1)))) ⊆
      convexHull ℝ (b '' (s : Set (Fin (d+1)))) :=
    convexHull_mono (Set.image_mono hsub)
  refine ⟨v,hvt,?_,hA.injOn.mono hface,?_⟩
  · intro x hx
    rw [← himage]
    exact mem_image_of_mem A hx
  · intro y hy
    rw [← himage] at hy
    exact hy

end RitzPk.Completion.Public.AvailableHost
