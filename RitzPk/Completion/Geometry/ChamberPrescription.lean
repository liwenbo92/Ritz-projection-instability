import RitzPk.Completion.Geometry.ChamberLayers

/-! Use the full level-k grid as an ambient polytopal complex.
All the selected layers and their exposed lower-dimensional faces
lie in this one ambient complex. The ordinary and split trace
lemmas can therefore be used without a second slicing argument. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Chamber
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar Set
open Transition (Point Addr Mesh Cell Order box cell standard cell_cover cell_exposed
  cell_nonempty cell_subset traceGrid trace_finite Generated generated_local)
open scoped Classical

variable {d a b k l : ℕ}

def tops (d a b k : ℕ) : Set (Cell d) :=
  {P | ∃ v : Addr d k, Leaf a b v ∧ ∃ σ : Order d, P = cell v σ}

def layer (d a b k : ℕ) : Set (Cell d) := polytopalFaceClosure (tops d a b k)

theorem ambient : layer d a b k ⊆ Transition.layer d k k k := by
  rintro P ⟨hne,Q,⟨v,_,σ,hQ⟩,hex⟩
  exact ⟨hne,Q,⟨v,⟨le_rfl,le_rfl,Or.inl rfl,Or.inl rfl⟩,σ,hQ⟩,hex⟩

theorem tops_poly (P : Cell d) (hP : P ∈ tops d a b k) :
    ∃ V : Finset (Point d), convexHull ℝ (V : Cell d) = P := by
  obtain ⟨v,_,σ,rfl⟩ := hP
  exact Transition.cell_poly v σ

theorem layer_closed (P : Cell d) (hP : P ∈ layer d a b k) (F : Cell d)
    (hF : IsExposed ℝ P F) (hne : F.Nonempty) : F ∈ layer d a b k :=
  polytopalFaceClosure_closed_under_subfaces tops_poly hP hF hne

theorem in_layer {x : Point d} :
    x ∈ ⋃₀ layer d a b k ↔ ∃ v : Addr d k, Leaf a b v ∧ x ∈ box v := by
  rw [layer,sUnion_polytopalFaceClosure]
  constructor
  · rintro ⟨_,⟨v,hv,σ,rfl⟩,hx⟩
    exact ⟨v,hv,cell_subset v σ hx⟩
  · rintro ⟨v,hv,hx⟩
    obtain ⟨σ,hσ⟩ := cell_cover hx
    exact ⟨_,⟨v,hv,σ,rfl⟩,hσ⟩

theorem layer_cut {x : Point d} (hx : x ∈ ⋃₀ layer d a b k)
    {u : Addr d k} (hu : x ∈ box u) :
    ∃ P ∈ layer d a b k, P ⊆ box u ∧ x ∈ P := by
  obtain ⟨v,hv,hxv⟩ := in_layer.mp hx
  obtain ⟨σ,hσ⟩ := cell_cover hxv
  obtain ⟨τ,hτ⟩ := cell_cover hu
  exact ⟨cell v σ ∩ cell u τ, ⟨⟨x,hσ,hτ⟩,_,⟨v,hv,σ,rfl⟩,cell_exposed v u σ τ⟩,
    inter_subset_right.trans (cell_subset u τ),hσ,hτ⟩

/-- Only the terminal layer and regions that are at least eight
local units inside the ordered chamber must have uncut simplices. -/
def kept (d a b k : ℕ) : Set (Cell d) :=
  {P | P ∈ layer d a b k ∧ (k = b ∨ ∃ v : Addr d k, Deep v 8 ∧ P ⊆ box v)}

def divided (d a b k : ℕ) : Set (Cell d) :=
  {P | P ∈ layer d a b k ∧ k < b ∧ ∃ v : Addr d k, ¬ Deep v 4 ∧ P ⊆ box v}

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
  exact hw ((hv x (hn hp)).neighbor (hm hq))

abbrev insideGrid (d a b k : ℕ) := traceGrid (kept d a b k) k
abbrev outsideGrid (d a b k : ℕ) := traceGrid (divided d a b k) (k+1)

theorem inside_space : (insideGrid d a b k).space = ⋃₀ kept d a b k :=
  Transition.trace_space (kept_sub.trans ambient) (Or.inl rfl)

theorem outside_space : (outsideGrid d a b k).space = ⋃₀ divided d a b k :=
  Transition.trace_space (split_sub.trans ambient) (Or.inr rfl)

structure Fills (a b k : ℕ) (L : Mesh d) : Prop where
  space : L.space = ⋃₀ layer d a b k
  finite : L.faces.Finite
  inside : insideGrid d a b k ≤ L
  outside : outsideGrid d a b k ≤ L
  prescribed : ∀ s ∈ L.faces, (s : Cell d) ⊆ ⋃₀ kept d a b k → s ∈ (standard d k).faces
  sub : ∀ s ∈ L.faces, ∃ P ∈ layer d a b k, (s : Cell d) ⊆ P
  generated : ∀ s ∈ L.faces, ∀ x ∈ s, Generated k x

theorem fill (d a b k : ℕ) : ∃ L : Mesh d, Fills a b k L := by
  let D := kept d a b k ∪ divided d a b k
  have hdis : Disjoint (insideGrid d a b k).space (outsideGrid d a b k).space := by
    rw [inside_space,outside_space]
    exact separated
  let B := disjointUnionComplex _ _ hdis
  have hB : B.space = ⋃₀ D := by
    unfold B
    rw [disjointUnionComplex_space,inside_space,outside_space]
    ext x
    constructor
    · rintro (⟨P,hP,hx⟩ | ⟨P,hP,hx⟩)
      · exact ⟨P,Or.inl hP,hx⟩
      · exact ⟨P,Or.inr hP,hx⟩
    · rintro ⟨P,hP | hP,hx⟩
      · exact Or.inl ⟨P,hP,hx⟩
      · exact Or.inr ⟨P,hP,hx⟩
  have hf : B.faces.Finite :=
    disjointUnionComplex_finite_faces _ _ hdis (trace_finite _ _) (trace_finite _ _)
  have hsub : ∀ s ∈ B.faces, ∃ P ∈ D, (s : Cell d) ⊆ P := by
    rintro s (⟨_,P,hP,hs⟩ | ⟨_,P,hP,hs⟩)
    · exact ⟨P,Or.inl hP,hs⟩
    · exact ⟨P,Or.inr hP,hs⟩
  have hvertices : ∀ s ∈ B.faces, ∀ x ∈ s, Generated k x := by
    rintro s (hs | hs) x hx
    · exact Or.inl ⟨s,hs.1,hx⟩
    · exact Or.inr (Or.inl ⟨s,hs.1,hx⟩)
  obtain ⟨L,hL,hfin,hpres,_,hcov,htag⟩ :=
    Transition.triangulate_tagged (layer d a b k) D
      (union_subset kept_sub split_sub) (fun _ h => h.1)
      (fun P hP => Transition.layer_poly P (ambient hP))
      (fun P hP Q hQ => Transition.layer_meet P (ambient hP) Q (ambient hQ))
      layer_closed prescribed_closed B hB hf hsub (Generated k)
      (fun P hP => Transition.generated_center P (ambient hP)) hvertices
      (Transition.layer_finite.subset ambient)
  have hle : B ≤ L := le_of_restrictComplex_eq L B _ hpres
  refine ⟨L,hL,hfin,fun _ hs => hle (Or.inl hs),fun _ hs => hle (Or.inr hs),?_,hcov,htag⟩
  intro s hs hkept
  have hsB : s ∈ B.faces := by
    rw [← hpres]
    exact ⟨hs,fun x hx => by
      obtain ⟨P,hP,hxP⟩ := hkept hx
      exact ⟨P,Or.inl hP,hxP⟩⟩
  rcases hsB with hsB | hsB
  · exact hsB.1
  · obtain ⟨x,hx⟩ := L.nonempty_of_mem_faces hs
    have hxo := (outsideGrid d a b k).subset_space hsB hx
    rw [outside_space] at hxo
    exact False.elim (disjoint_left.mp separated (hkept hx) hxo)

end RitzPk.Completion.Geometry.Chamber
