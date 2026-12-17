import RitzMain.Geometry.SupportingFaceCover
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
Literal restriction of a geometric simplicial complex and gluing over common
exposed polytopal faces. Supporting-level cuts are proved for the actual finite
vertices. Cross-cell gluing follows from agreement of the already constructed
restrictions, rather than from a requested simplex-intersection conclusion.
The finite facewise construction that supplies those restrictions is separate.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def restrictComplex (K : _root_.Geometry.SimplicialComplex ℝ E) (F : Set E) :
    _root_.Geometry.SimplicialComplex ℝ E := by
  refine {
    faces := {s | s ∈ K.faces ∧ (s : Set E) ⊆ F}
    isRelLowerSet_faces := ?_
    indep := fun hs => K.indep hs.1
    inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1 }
  intro s hs
  refine ⟨K.nonempty_of_mem_faces hs.1, ?_⟩
  intro t hts htne
  exact ⟨K.down_closed hs.1 hts htne, fun _ hx => hs.2 (hts hx)⟩

theorem restrictComplex_mem_faces (K : _root_.Geometry.SimplicialComplex ℝ E)
    (F : Set E) (s : Finset E) :
    s ∈ (restrictComplex K F).faces ↔ s ∈ K.faces ∧ (s : Set E) ⊆ F := Iff.rfl

theorem restrictComplex_finite_faces (K : _root_.Geometry.SimplicialComplex ℝ E)
    (F : Set E) (hK : K.faces.Finite) : (restrictComplex K F).faces.Finite :=
  hK.subset (fun _ hs => hs.1)

theorem restrictComplex_inter (K : _root_.Geometry.SimplicialComplex ℝ E) (F G : Set E) :
    restrictComplex (restrictComplex K F) G = restrictComplex K (F ∩ G) := by
  ext s
  change ((s ∈ K.faces ∧ (s : Set E) ⊆ F) ∧ (s : Set E) ⊆ G) ↔
    s ∈ K.faces ∧ (s : Set E) ⊆ F ∩ G
  constructor
  · rintro ⟨⟨hs, hsF⟩, hsG⟩
    exact ⟨hs, fun x hx => ⟨hsF hx, hsG hx⟩⟩
  · rintro ⟨hs, hsFG⟩
    exact ⟨⟨hs, fun x hx => (hsFG hx).1⟩, fun x hx => (hsFG hx).2⟩

/-- An actual supporting face cuts a simplex in the hull of its own vertices
lying in that face. The ambient set need only contain the simplex hull. -/
theorem convexHull_inter_isExposed {P F S : Set E} (hF : IsExposed ℝ P F)
    (hSP : convexHull ℝ S ⊆ P) :
    convexHull ℝ S ∩ F = convexHull ℝ (S ∩ F) := by
  obtain rfl | hne := F.eq_empty_or_nonempty
  · simp
  obtain ⟨l, hl⟩ := hF hne
  obtain ⟨z, hz⟩ := hne
  have hzmax : z ∈ P ∧ ∀ y ∈ P, l y ≤ l z := by
    simpa only [hl, mem_setOf_eq] using hz
  have hchar : F = P ∩ {y | l y = l z} := by
    ext y
    constructor
    · intro hy
      have hymax : y ∈ P ∧ ∀ w ∈ P, l w ≤ l y := by
        simpa only [hl, mem_setOf_eq] using hy
      exact ⟨hymax.1, le_antisymm (hzmax.2 y hymax.1) (hymax.2 z hzmax.1)⟩
    · rintro ⟨hyP, hly⟩
      rw [hl]
      exact ⟨hyP, fun w hw => hly ▸ hzmax.2 w hw⟩
  have hSP' : S ⊆ P := (subset_convexHull ℝ S).trans hSP
  have hcut := convexHull_inter_supporting_level S l (l z)
    (fun y hy => hzmax.2 y (hSP' hy))
  have hleft : convexHull ℝ S ∩ F = convexHull ℝ S ∩ {y | l y = l z} := by
    rw [hchar]
    ext y
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hSP h.1, h.2⟩⟩
  have hright : S ∩ F = S ∩ {y | l y = l z} := by
    rw [hchar]
    ext y
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hSP' h.1, h.2⟩⟩
  rw [hleft, hright]
  exact hcut

theorem restrictComplex_space_of_isExposed (K : _root_.Geometry.SimplicialComplex ℝ E)
    {P F : Set E} (hF : IsExposed ℝ P F) (hKP : K.space ⊆ P) :
    (restrictComplex K F).space = K.space ∩ F := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s, ⟨hs, hsF⟩, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    have hcut := convexHull_inter_isExposed hF
      ((_root_.Geometry.SimplicialComplex.convexHull_subset_space hs).trans hKP)
    have hxcut : x ∈ convexHull ℝ ((s : Set E) ∩ F) := by
      apply convexHull_mono _ hxs
      exact fun _ hy => ⟨hy, hsF hy⟩
    rw [← hcut] at hxcut
    exact ⟨_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hxs⟩, hxcut.2⟩
  · rintro x ⟨hxK, hxF⟩
    obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hxK
    let t := s.filter (fun y => y ∈ F)
    have htcoe : (t : Set E) = (s : Set E) ∩ F := by ext y; simp [t]
    have hxt : x ∈ convexHull ℝ (t : Set E) := by
      rw [htcoe, ← convexHull_inter_isExposed hF
        ((_root_.Geometry.SimplicialComplex.convexHull_subset_space hs).trans hKP)]
      exact ⟨hxs, hxF⟩
    have htne : t.Nonempty := convexHull_nonempty_iff.mp ⟨x, hxt⟩
    have htK : t ∈ K.faces := K.down_closed hs (Finset.filter_subset _ _) htne
    exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨t, ⟨htK, by rw [htcoe]; exact inter_subset_right⟩, hxt⟩

/-- Two local triangulations with identical restrictions to their actual
common exposed cell face have the required geometric simplex intersections. -/
theorem complex_inter_of_common_restriction
    (K L : _root_.Geometry.SimplicialComplex ℝ E) {P Q : Set E}
    (hKP : K.space ⊆ P) (hLQ : L.space ⊆ Q)
    (hPface : IsExposed ℝ P (P ∩ Q)) (hQface : IsExposed ℝ Q (P ∩ Q))
    (hmatch : restrictComplex K (P ∩ Q) = restrictComplex L (P ∩ Q))
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ L.faces) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  classical
  apply Subset.antisymm
  · rintro x ⟨hxs, hxt⟩
    have hxPQ : x ∈ P ∩ Q :=
      ⟨hKP (_root_.Geometry.SimplicialComplex.convexHull_subset_space hs hxs),
       hLQ (_root_.Geometry.SimplicialComplex.convexHull_subset_space ht hxt)⟩
    let u := s.filter (fun y => y ∈ P ∩ Q)
    let v := t.filter (fun y => y ∈ P ∩ Q)
    have hucoe : (u : Set E) = (s : Set E) ∩ (P ∩ Q) := by ext y; simp [u]
    have hvcoe : (v : Set E) = (t : Set E) ∩ (P ∩ Q) := by ext y; simp [v]
    have hxu : x ∈ convexHull ℝ (u : Set E) := by
      rw [hucoe, ← convexHull_inter_isExposed hPface
        ((_root_.Geometry.SimplicialComplex.convexHull_subset_space hs).trans hKP)]
      exact ⟨hxs, hxPQ⟩
    have hxv : x ∈ convexHull ℝ (v : Set E) := by
      rw [hvcoe, ← convexHull_inter_isExposed hQface
        ((_root_.Geometry.SimplicialComplex.convexHull_subset_space ht).trans hLQ)]
      exact ⟨hxt, hxPQ⟩
    have hu : u ∈ (restrictComplex K (P ∩ Q)).faces :=
      ⟨K.down_closed hs (Finset.filter_subset _ _) (convexHull_nonempty_iff.mp ⟨x, hxu⟩),
       by rw [hucoe]; exact inter_subset_right⟩
    have hv : v ∈ (restrictComplex L (P ∩ Q)).faces :=
      ⟨L.down_closed ht (Finset.filter_subset _ _) (convexHull_nonempty_iff.mp ⟨x, hxv⟩),
       by rw [hvcoe]; exact inter_subset_right⟩
    rw [← hmatch] at hv
    have hxuv := (restrictComplex K (P ∩ Q)).inter_subset_convexHull hu hv ⟨hxu, hxv⟩
    apply convexHull_mono _ hxuv
    rintro y ⟨hyu, hyv⟩
    exact ⟨(Finset.mem_filter.mp hyu).1, (Finset.mem_filter.mp hyv).1⟩
  · exact subset_inter (convexHull_mono inter_subset_left) (convexHull_mono inter_subset_right)

variable {ι : Type*}

/-- Union of actual compatible local complexes. Compatibility is consumed
here; the exposed-face theorem above derives it from common restrictions. -/
def unionComplex (C : Set ι) (K : ι → _root_.Geometry.SimplicialComplex ℝ E)
    (hcross : ∀ i ∈ C, ∀ j ∈ C, ∀ s ∈ (K i).faces, ∀ t ∈ (K j).faces,
      convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
        convexHull ℝ ((s : Set E) ∩ (t : Set E))) :
    _root_.Geometry.SimplicialComplex ℝ E := by
  refine {
    faces := {s | ∃ i ∈ C, s ∈ (K i).faces}
    isRelLowerSet_faces := ?_
    indep := ?_
    inter_subset_convexHull := ?_ }
  · rintro s ⟨i, hi, hs⟩
    exact ⟨(K i).nonempty_of_mem_faces hs,
      fun _ hts htne => ⟨i, hi, (K i).down_closed hs hts htne⟩⟩
  · rintro s ⟨i, hi, hs⟩
    exact (K i).indep hs
  · rintro s t ⟨i, hi, hs⟩ ⟨j, hj, ht⟩
    exact hcross i hi j hj s hs t ht

theorem unionComplex_mem_faces (C : Set ι) (K : ι → _root_.Geometry.SimplicialComplex ℝ E)
    (hcross) (s : Finset E) :
    s ∈ (unionComplex C K hcross).faces ↔ ∃ i ∈ C, s ∈ (K i).faces := Iff.rfl

theorem unionComplex_space (C : Set ι) (K : ι → _root_.Geometry.SimplicialComplex ℝ E)
    (hcross) : (unionComplex C K hcross).space = ⋃ i ∈ C, (K i).space := by
  ext x
  constructor
  · rintro hx
    obtain ⟨s, ⟨i, hi, hs⟩, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact mem_iUnion₂.mpr ⟨i, hi, _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, hs, hxs⟩⟩
  · intro hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨s, hs, hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s, ⟨i, hi, hs⟩, hxs⟩

theorem unionComplex_finite_faces (C : Set ι) (K : ι → _root_.Geometry.SimplicialComplex ℝ E)
    (hcross) (hC : C.Finite) (hK : ∀ i ∈ C, (K i).faces.Finite) :
    (unionComplex C K hcross).faces.Finite := by
  have h := hC.biUnion hK
  exact h.subset (fun _ ⟨i, hi, hs⟩ => mem_iUnion₂.mpr ⟨i, hi, hs⟩)

end
end RitzMain.Geometry.Collar
