import RitzMain.Geometry.CompatibleComplexUnion

/-!
Gluing along an actual common geometric subcomplex. Coverage of the physical
intersection by that subcomplex derives cross-simplex compatibility. In the
collar application the subcomplexes are the constructed boundary traces.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem le_of_restrictComplex_eq (K B : _root_.Geometry.SimplicialComplex ℝ E)
    (S : Set E) (h : restrictComplex K S = B) : B ≤ K := by
  intro s hs
  have hs' : s ∈ (restrictComplex K S).faces := by rw [h]; exact hs
  exact hs'.1

theorem cross_of_common_subcomplex (K L B : _root_.Geometry.SimplicialComplex ℝ E)
    (hBK : B ≤ K) (hBL : B ≤ L) (hcover : K.space ∩ L.space ⊆ B.space)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ L.faces) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  classical
  apply Subset.antisymm
  · intro x hx
    have hxB : x ∈ B.space := hcover
      ⟨_root_.Geometry.SimplicialComplex.convexHull_subset_space hs hx.1,
       _root_.Geometry.SimplicialComplex.convexHull_subset_space ht hx.2⟩
    obtain ⟨u, hu, hxu⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxB
    let v := t ∩ u
    have hxv : x ∈ convexHull ℝ (v : Set E) := by
      simpa only [v, Finset.coe_inter] using
        (L.inter_subset_convexHull ht (hBL hu) ⟨hx.2, hxu⟩)
    have hvne : v.Nonempty := convexHull_nonempty_iff.mp ⟨x, hxv⟩
    have hvB : v ∈ B.faces := B.down_closed hu Finset.inter_subset_right hvne
    have hxsv := K.inter_subset_convexHull hs (hBK hvB) ⟨hx.1, hxv⟩
    have hsub : (s : Set E) ∩ (v : Set E) ⊆ (s : Set E) ∩ (t : Set E) := by
      rintro y ⟨hys, hyv⟩
      exact ⟨hys, (Finset.mem_inter.mp hyv).1⟩
    exact convexHull_mono hsub hxsv
  · exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

def commonSubcomplexJoin (K L B : _root_.Geometry.SimplicialComplex ℝ E)
    (hBK : B ≤ K) (hBL : B ≤ L) (hcover : K.space ∩ L.space ⊆ B.space) :
    _root_.Geometry.SimplicialComplex ℝ E :=
  compatibleUnionComplex K L (fun _ hs _ ht => cross_of_common_subcomplex K L B hBK hBL hcover hs ht)

theorem commonSubcomplexJoin_mem_faces (K L B : _root_.Geometry.SimplicialComplex ℝ E)
    (hBK) (hBL) (hcover) (s : Finset E) :
    s ∈ (commonSubcomplexJoin K L B hBK hBL hcover).faces ↔ s ∈ K.faces ∨ s ∈ L.faces := Iff.rfl

theorem commonSubcomplexJoin_space (K L B : _root_.Geometry.SimplicialComplex ℝ E)
    (hBK) (hBL) (hcover) :
    (commonSubcomplexJoin K L B hBK hBL hcover).space = K.space ∪ L.space :=
  compatibleUnionComplex_space K L _

theorem commonSubcomplexJoin_finite_faces (K L B : _root_.Geometry.SimplicialComplex ℝ E)
    (hBK) (hBL) (hcover) (hK : K.faces.Finite) (hL : L.faces.Finite) :
    (commonSubcomplexJoin K L B hBK hBL hcover).faces.Finite :=
  compatibleUnionComplex_finite_faces K L _ hK hL

end
end RitzMain.Geometry.Collar
