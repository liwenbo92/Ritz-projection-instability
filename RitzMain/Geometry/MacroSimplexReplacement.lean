import RitzMain.Geometry.SimplexBoundaryComplex
import RitzMain.Geometry.ExposedComplexGluing
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
Actual replacement of one full macro simplex by a constructed filling.

The old full macro is proved maximal from its affine basis. Only that maximal
face is removed, and the new filling is glued through its literal canonical
boundary restriction. Cross-simplex compatibility is derived by cutting a new
simplex with the old common vertex face and using the old complex's own rule.
No exposure of an arbitrary old neighboring simplex and no cross-gluing oracle
are inputs. Locality is geometric containment, not induced restriction to the
complement of the macro interior.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}

/-- A full affine-basis face is already maximal in the actual old complex.
The affine-independent cardinal bound discharges maximality as an output. -/
theorem basis_macro_mem_facets (K : _root_.Geometry.SimplicialComplex ℝ E)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (hmacro : basisCellVertices b ∈ K.faces) :
    basisCellVertices b ∈ K.facets := by
  classical
  refine ⟨hmacro, ?_⟩
  intro t ht hsub
  have hspan : affineSpan ℝ (basisCellVertices b : Set E) = ⊤ := by
    rw [coe_basisCellVertices]
    exact b.tot
  have hcard : t.card ≤ (basisCellVertices b).card :=
    (K.indep ht).card_le_card_of_subset_affineSpan (by rw [hspan]; exact subset_univ _)
  exact Finset.eq_of_subset_of_card_le hsub hcard

/-- Delete only the selected maximal face; all its proper faces remain. -/
def removeMacroComplex (K : _root_.Geometry.SimplicialComplex ℝ E) (s : Finset E)
    (hmax : s ∈ K.facets) : _root_.Geometry.SimplicialComplex ℝ E := by
  refine {
    faces := {t | t ∈ K.faces ∧ t ≠ s}
    isRelLowerSet_faces := ?_
    indep := fun ht => K.indep ht.1
    inter_subset_convexHull := fun ht hu => K.inter_subset_convexHull ht.1 hu.1 }
  rintro t ⟨ht, hts⟩
  refine ⟨K.nonempty_of_mem_faces ht, ?_⟩
  intro u hut hune
  refine ⟨K.down_closed ht hut hune, ?_⟩
  intro hus
  apply hts
  exact (hmax.2 ht (hus ▸ hut)).symm

theorem removeMacroComplex_mem_faces (K : _root_.Geometry.SimplicialComplex ℝ E)
    (s : Finset E) (hmax : s ∈ K.facets) (t : Finset E) :
    t ∈ (removeMacroComplex K s hmax).faces ↔ t ∈ K.faces ∧ t ≠ s := Iff.rfl

theorem removeMacroComplex_le (K : _root_.Geometry.SimplicialComplex ℝ E)
    (s : Finset E) (hmax : s ∈ K.facets) : removeMacroComplex K s hmax ≤ K :=
  fun _ ht => ht.1

theorem removeMacroComplex_finite_faces (K : _root_.Geometry.SimplicialComplex ℝ E)
    (s : Finset E) (hmax : s ∈ K.facets) (hfinite : K.faces.Finite) :
    (removeMacroComplex K s hmax).faces.Finite := hfinite.subset (fun _ ht => ht.1)

section Replacement

variable (K : _root_.Geometry.SimplicialComplex ℝ E)
    (b : AffineBasis (Fin (d + 1)) ℝ E) (hmacro : basisCellVertices b ∈ K.faces)
    (R : _root_.Geometry.SimplicialComplex ℝ E)
    (hRspace : R.space = convexHull ℝ (range b))
    (hRboundary : restrictComplex R (frontier (convexHull ℝ (range b))) = simplexBoundaryComplex b)

include hmacro hRspace hRboundary in
/-- Cut a new simplex by the old macro/neighbor vertex face. The cut is a
canonical old boundary simplex, so the old complex supplies the final rule. -/
theorem macroReplacement_new_old_inter {p t : Finset E}
    (hp : p ∈ R.faces) (ht : t ∈ K.faces) (htneq : t ≠ basisCellVertices b) :
    convexHull ℝ (p : Set E) ∩ convexHull ℝ (t : Set E) =
      convexHull ℝ ((p : Set E) ∩ (t : Set E)) := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hxp, hxt⟩
    have hpS : convexHull ℝ (p : Set E) ⊆ convexHull ℝ (range b) := by
      rw [← hRspace]
      exact _root_.Geometry.SimplicialComplex.convexHull_subset_space hp
    have hxmacro : x ∈ convexHull ℝ (basisCellVertices b : Set E) := by
      rw [coe_basisCellVertices]
      exact hpS hxp
    let u := basisCellVertices b ∩ t
    have hxu : x ∈ convexHull ℝ (u : Set E) := by
      simpa only [u, Finset.coe_inter] using K.inter_subset_convexHull hmacro ht ⟨hxmacro, hxt⟩
    have hune : u.Nonempty := convexHull_nonempty_iff.mp ⟨x, hxu⟩
    have hu : u ⊆ basisCellVertices b := Finset.inter_subset_left
    have huneq : u ≠ basisCellVertices b := by
      intro heq
      apply htneq
      apply Eq.symm
      apply (basis_macro_mem_facets K b hmacro).2 ht
      rw [← heq]
      exact Finset.inter_subset_right
    have huface := simplex_finset_vertex_face_mem_properSupportingFaces b u hune hu huneq
    let v := p.filter (fun y => y ∈ convexHull ℝ (u : Set E))
    have hvcoe : (v : Set E) = (p : Set E) ∩ convexHull ℝ (u : Set E) := by
      ext y
      simp [v]
    have hxv : x ∈ convexHull ℝ (v : Set E) := by
      rw [hvcoe, ← convexHull_inter_isExposed huface.2.2 hpS]
      exact ⟨hxp, hxu⟩
    have hvne : v.Nonempty := convexHull_nonempty_iff.mp ⟨x, hxv⟩
    have hvR : v ∈ R.faces := R.down_closed hp (Finset.filter_subset _ _) hvne
    have hvfront : (v : Set E) ⊆ frontier (convexHull ℝ (range b)) := by
      intro y hy
      exact proper_exposed_subset_frontier huface.2.2 huface.2.1 (Finset.mem_filter.mp hy).2
    have hvboundary : v ∈ (simplexBoundaryComplex b).faces := by
      have hv : v ∈ (restrictComplex R (frontier (convexHull ℝ (range b)))).faces := ⟨hvR, hvfront⟩
      rwa [hRboundary] at hv
    have hvcanonical := (simplexBoundaryComplex_mem_faces b v).mp hvboundary
    have hvK : v ∈ K.faces := K.down_closed hmacro hvcanonical.2.1 hvcanonical.1
    have hxvt := K.inter_subset_convexHull hvK ht ⟨hxv, hxt⟩
    apply convexHull_mono _ hxvt
    rintro y ⟨hyv, hyt⟩
    exact ⟨(Finset.mem_filter.mp hyv).1, hyt⟩
  · exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

/-- The actual replacement, with exactly the retained old faces and all
faces of the already constructed filling. -/
def replaceMacroComplex : _root_.Geometry.SimplicialComplex ℝ E := by
  let Old := removeMacroComplex K (basisCellVertices b) (basis_macro_mem_facets K b hmacro)
  refine {
    faces := Old.faces ∪ R.faces
    isRelLowerSet_faces := ?_
    indep := ?_
    inter_subset_convexHull := ?_ }
  · intro t ht
    rcases ht with ht | ht
    · exact ⟨Old.nonempty_of_mem_faces ht,
        fun _ hut hune => Or.inl (Old.down_closed ht hut hune)⟩
    · exact ⟨R.nonempty_of_mem_faces ht,
        fun _ hut hune => Or.inr (R.down_closed ht hut hune)⟩
  · intro t ht
    rcases ht with ht | ht
    · exact Old.indep ht
    · exact R.indep ht
  · intro s t hs ht
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact Old.inter_subset_convexHull hs ht
    · have h := (macroReplacement_new_old_inter K b hmacro R hRspace hRboundary ht hs.1 hs.2).subset
      simpa only [inter_comm] using h
    · exact (macroReplacement_new_old_inter K b hmacro R hRspace hRboundary hs ht.1 ht.2).subset
    · exact R.inter_subset_convexHull hs ht

theorem replaceMacroComplex_mem_faces (t : Finset E) :
    t ∈ (replaceMacroComplex K b hmacro R hRspace hRboundary).faces ↔
      (t ∈ K.faces ∧ t ≠ basisCellVertices b) ∨ t ∈ R.faces := Iff.rfl

theorem replaceMacroComplex_space :
    (replaceMacroComplex K b hmacro R hRspace hRboundary).space = K.space := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    rcases ht with ⟨htK, _htneq⟩ | htR
    · exact _root_.Geometry.SimplicialComplex.convexHull_subset_space htK hxt
    · have hxR := _root_.Geometry.SimplicialComplex.convexHull_subset_space htR hxt
      have hxS : x ∈ convexHull ℝ (range b) := by rwa [← hRspace]
      apply _root_.Geometry.SimplicialComplex.convexHull_subset_space hmacro
      rwa [coe_basisCellVertices]
  · intro x hx
    obtain ⟨t, ht, hxt⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    by_cases heq : t = basisCellVertices b
    · have hxS : x ∈ convexHull ℝ (range b) := by
        simpa only [heq, coe_basisCellVertices] using hxt
      have hxR : x ∈ R.space := by rw [hRspace]; exact hxS
      obtain ⟨p, hp, hxp⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxR
      exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨p, Or.inr hp, hxp⟩
    · exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t, Or.inl ⟨ht, heq⟩, hxt⟩

theorem replaceMacroComplex_finite_faces (hKfinite : K.faces.Finite) (hRfinite : R.faces.Finite) :
    (replaceMacroComplex K b hmacro R hRspace hRboundary).faces.Finite :=
  (hKfinite.subset (fun _ ht => ht.1)).union hRfinite

theorem replaceMacroComplex_old_face_mem {t : Finset E} (ht : t ∈ K.faces)
    (htneq : t ≠ basisCellVertices b) :
    t ∈ (replaceMacroComplex K b hmacro R hRspace hRboundary).faces := Or.inl ⟨ht, htneq⟩

theorem replaceMacroComplex_filling_le : R ≤ replaceMacroComplex K b hmacro R hRspace hRboundary :=
  fun _ ht => Or.inr ht

include hRspace in
theorem replaceMacroComplex_filling_face_hull_subset {t : Finset E} (ht : t ∈ R.faces) :
    convexHull ℝ (t : Set E) ⊆ convexHull ℝ (range b) := by
  rw [← hRspace]
  exact _root_.Geometry.SimplicialComplex.convexHull_subset_space ht

theorem replaceMacroComplex_new_face_hull_subset {t : Finset E}
    (ht : t ∈ (replaceMacroComplex K b hmacro R hRspace hRboundary).faces) (htnot : t ∉ K.faces) :
    convexHull ℝ (t : Set E) ⊆ convexHull ℝ (range b) := by
  rcases ht with ⟨htK, _htneq⟩ | htR
  · exact False.elim (htnot htK)
  · exact replaceMacroComplex_filling_face_hull_subset b R hRspace htR

/-- Literal regional restrictions agree on sets disjoint from the closed
macro body. No induced-complement-of-interior assertion is used. -/
theorem replaceMacroComplex_restrict_disjoint {H : Set E}
    (hHS : Disjoint H (convexHull ℝ (range b))) :
    restrictComplex (replaceMacroComplex K b hmacro R hRspace hRboundary) H = restrictComplex K H := by
  ext t
  constructor
  · rintro ⟨⟨htK, _htneq⟩ | htR, htH⟩
    · exact ⟨htK, htH⟩
    · obtain ⟨x, hx⟩ := R.nonempty_of_mem_faces htR
      have hxS : x ∈ convexHull ℝ (range b) := by
        rw [← hRspace]
        exact R.subset_space htR hx
      exact False.elim (Set.disjoint_left.mp hHS (htH hx) hxS)
  · rintro ⟨htK, htH⟩
    refine ⟨Or.inl ⟨htK, ?_⟩, htH⟩
    intro heq
    obtain ⟨x, hx⟩ := K.nonempty_of_mem_faces htK
    have hxS : x ∈ convexHull ℝ (range b) := by
      rw [← coe_basisCellVertices b]
      exact subset_convexHull ℝ _ (heq ▸ hx)
    exact Set.disjoint_left.mp hHS (htH hx) hxS

include hmacro hRspace hRboundary in
theorem exists_macro_simplex_replacement (hKfinite : K.faces.Finite) (hRfinite : R.faces.Finite) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ E,
      L.space = K.space ∧ L.faces.Finite ∧ R ≤ L ∧
      (∀ t ∈ K.faces, t ≠ basisCellVertices b → t ∈ L.faces) ∧
      (∀ t ∈ L.faces, t ∉ K.faces → convexHull ℝ (t : Set E) ⊆ convexHull ℝ (range b)) := by
  refine ⟨replaceMacroComplex K b hmacro R hRspace hRboundary,
    replaceMacroComplex_space K b hmacro R hRspace hRboundary,
    replaceMacroComplex_finite_faces K b hmacro R hRspace hRboundary hKfinite hRfinite,
    replaceMacroComplex_filling_le K b hmacro R hRspace hRboundary, ?_, ?_⟩
  · exact fun _ ht hneq => replaceMacroComplex_old_face_mem K b hmacro R hRspace hRboundary ht hneq
  · exact fun _ ht hnot => replaceMacroComplex_new_face_hull_subset K b hmacro R hRspace hRboundary ht hnot

end Replacement

end
end RitzMain.Geometry.Collar
