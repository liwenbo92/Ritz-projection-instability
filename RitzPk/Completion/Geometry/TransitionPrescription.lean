import RitzPk.Completion.Geometry.TransitionKuhn
import RitzMain.Geometry.PolytopalTriangulationInduction
import RitzMain.Geometry.PrescribedAnnulusEnds
import RitzMain.Geometry.CommonSubcomplexGluing

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Transition
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar Set
open scoped Classical

variable {d a b k l : ℕ}

/-- Keep only simplices of the uniform mesh supported on a single
prescribed polytope. A vertex-set restriction to the *union* of the
polytopes would not suffice here. -/
def traceGrid (D : Set (Cell d)) (l : ℕ) : Mesh d := by
  refine {
    faces := {s | s ∈ (standard d l).faces ∧ ∃ P ∈ D, (s : Cell d) ⊆ P}
    isRelLowerSet_faces := ?_
    indep := fun hs => (standard d l).indep hs.1
    inter_subset_convexHull := fun hs ht => (standard d l).inter_subset_convexHull hs.1 ht.1 }
  rintro s ⟨hs,P,hP,hsP⟩
  refine ⟨(standard d l).nonempty_of_mem_faces hs,?_⟩
  intro t hts ht
  exact ⟨(standard d l).down_closed hs hts ht,P,hP,fun _ hx => hsP (hts hx)⟩

theorem trace_finite (D : Set (Cell d)) (l : ℕ) : (traceGrid D l).faces.Finite :=
  (cubeGridReferenceComplex_finite_faces (d := d) _ (count_pos l)).subset (fun _ hs => hs.1)

/-- Slice an actual finer simplex by an exposed face of *any* cell of
the coarse grid, not necessarily its own parent. -/
theorem trace_hit {P : Cell d} (hP : P ∈ layer d a b k)
    (hl : l = k ∨ l = k+1) {x : Point d} (hx : x ∈ P) :
    ∃ s ∈ (standard d l).faces, (s : Cell d) ⊆ P ∧ x ∈ convexHull ℝ (s : Cell d) := by
  obtain ⟨_,_,⟨v,_,σ,rfl⟩,he⟩ := hP
  have hcube := box_subset v (cell_subset v σ (he.subset hx))
  obtain ⟨w,hw⟩ := box_cover l hcube
  obtain ⟨τ,hτ⟩ := cell_cover hw
  have hparent : ∃ (z : Addr d k) (π : Order d), cell w τ ⊆ cell z π := by
    rcases hl with rfl | rfl
    · exact ⟨w,τ,Subset.refl _⟩
    · exact one_step w τ
  obtain ⟨z,π,hz⟩ := hparent
  have hcut : IsExposed ℝ (cell z π) (cell z π ∩ P) :=
    isExposed_inter_with_face_of_other_cell (cell_poly z π)
      (cell_exposed z v π σ) he (Subset.refl _)
  let V := basisCellVertices (basis w τ)
  let s := V.filter (fun y => y ∈ P)
  have hs : (s : Cell d) = range (basis w τ) ∩ P := by
    have hv : (V : Cell d) = range (basis w τ) := coe_basisCellVertices _
    rw [← hv]
    ext y
    exact Finset.mem_filter
  have hch : x ∈ convexHull ℝ (s : Cell d) := by
    rw [hs]
    have ht : x ∈ convexHull ℝ (range (basis w τ) ∩ (cell z π ∩ P)) := by
      rw [← convexHull_inter_isExposed hcut (show convexHull ℝ (range (basis w τ)) ⊆
        cell z π from hz)]
      exact ⟨hτ,hz hτ,hx⟩
    apply convexHull_mono _ ht
    exact fun _ hy => ⟨hy.1,hy.2.2⟩
  have hn : s.Nonempty := convexHull_nonempty_iff.mp ⟨x,hch⟩
  refine ⟨s,(standard_mem _).mpr ⟨hn,w,τ,?_⟩,?_,hch⟩
  · rw [hs]
    exact inter_subset_left
  · rw [hs]
    exact inter_subset_right

theorem trace_space {D : Set (Cell d)} (hD : D ⊆ layer d a b k) (hl : l = k ∨ l = k+1) :
    (traceGrid D l).space = ⋃₀ D := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,⟨_,P,hP,hs⟩,hx⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
    have hc := (polytopalFaceClosure_convex_compact tops_poly (hD hP)).1
    exact ⟨P,hP,convexHull_min hs hc hx⟩
  · rintro ⟨P,hP,hx⟩
    obtain ⟨s,hs,hsP,hxs⟩ := trace_hit (hD hP) hl hx
    exact _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,⟨hs,P,hP,hsP⟩,hxs⟩

def kept (d a b k : ℕ) : Set (Cell d) :=
  {P | P ∈ layer d a b k ∧ (k = b ∨ ∃ v : Addr d k, Deep v 2 ∧ P ⊆ box v)}

def divided (d a b k : ℕ) : Set (Cell d) :=
  {P | P ∈ layer d a b k ∧ k < b ∧ ∃ v : Addr d k, ¬ Deep v 1 ∧ P ⊆ box v}

theorem kept_sub : kept d a b k ⊆ layer d a b k := fun _ h => h.1
theorem split_sub : divided d a b k ⊆ layer d a b k := fun _ h => h.1

theorem prescribed_closed (P : Cell d) (hP : P ∈ kept d a b k ∪ divided d a b k)
    (F : Cell d) (hF : IsExposed ℝ P F) (hne : F.Nonempty) :
    F ∈ kept d a b k ∪ divided d a b k := by
  rcases hP with ⟨hp,h⟩ | ⟨hp,hl,v,hv,hPv⟩
  · refine Or.inl ⟨layer_closed _ hp _ hF hne,?_⟩
    rcases h with h | ⟨v,hv,hPv⟩
    · exact Or.inl h
    · exact Or.inr ⟨v,hv,hF.subset.trans hPv⟩
  · exact Or.inr ⟨layer_closed _ hp _ hF hne,hl,v,hv,hF.subset.trans hPv⟩

theorem separated : Disjoint (⋃₀ kept d a b k) (⋃₀ divided d a b k) := by
  apply disjoint_left.mpr
  rintro x ⟨P,⟨_,hd⟩,hp⟩ ⟨Q,⟨_,hl,w,hw,hm⟩,hq⟩
  obtain ⟨v,hv,hn⟩ := hd.resolve_left hl.ne
  exact hw (StrictClear.deep ((hv.clear (hn hp)).weaken (by norm_num : (↑(1:ℕ) : ℝ) < ↑(2:ℕ))) (hm hq))

abbrev insideGrid (d a b k : ℕ) := traceGrid (kept d a b k) k
abbrev outsideGrid (d a b k : ℕ) := traceGrid (divided d a b k) (k+1)

theorem inside_space : (insideGrid d a b k).space = ⋃₀ kept d a b k :=
  trace_space kept_sub (Or.inl rfl)

theorem outside_space : (outsideGrid d a b k).space = ⋃₀ divided d a b k :=
  trace_space split_sub (Or.inr rfl)

structure Fills (a b k : ℕ) (L : Mesh d) : Prop where
  space : L.space = ⋃₀ layer d a b k
  finite : L.faces.Finite
  inside : insideGrid d a b k ≤ L
  outside : outsideGrid d a b k ≤ L
  prescribed : ∀ s ∈ L.faces, (s : Cell d) ⊆ ⋃₀ kept d a b k → s ∈ (standard d k).faces
  exactCell : ∀ P ∈ layer d a b k, (restrictComplex L P).space = P
  sub : ∀ s ∈ L.faces, ∃ P ∈ layer d a b k, (s : Cell d) ⊆ P

end RitzPk.Completion.Geometry.Transition
