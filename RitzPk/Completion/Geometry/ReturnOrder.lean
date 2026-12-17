import RitzPk.Completion.Geometry.PersistentReferenceInheritedOrder

/-!
# Single-valued ordering of a mixed subdivision

Use the old physical height as primary key on the entire new vertex set.
The secondary key is used only in ties. Each old strictly increasing chain
retains exactly its previous permutation. This is sufficient to inherit
its ordered basis and hence its birth-coordinate similarity. We make no
claim that the numerical values of the new interpolated height coincide
with the old height.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PersistentReference.ReturnOrder
open RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement
open RitzMain.Geometry Set
open FixedChart (physicalVertex physicalVertex_injective reference_vertex_mem)
open scoped Classical

section Finite
variable {X : Type*} (U : Finset X) (f : X → ℝ)

/-- A total tie break only on the finite set of physical vertices. -/
def before (x y : X) : Prop :=
  f x < f y ∨ (f x = f y ∧ vertexRank U x < vertexRank U y)

theorem before_trans {x y z : X} (h : before U f x y) (h' : before U f y z) :
    before U f x z := by
  rcases h with h | ⟨he,h⟩ <;> rcases h' with h' | ⟨he',h'⟩
  · exact Or.inl (h.trans h')
  · exact Or.inl (h.trans_eq he')
  · exact Or.inl (he.trans_lt h')
  · exact Or.inr ⟨he.trans he',h.trans h'⟩

def lowerSet (x : X) : Finset X := U.filter (fun y => before U f y x)

def score (x : X) : ℝ := ((lowerSet U f x).card : ℝ)

theorem score_lt {x y : X} (hx : x ∈ U) (hxy : before U f x y) :
    score U f x < score U f y := by
  have h : lowerSet U f x ⊂ lowerSet U f y := by
    constructor
    · intro z hz
      obtain ⟨hu,h⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hu,before_trans U f h hxy⟩
    · intro ht
      have h : x ∈ lowerSet U f y := Finset.mem_filter.mpr ⟨hx,hxy⟩
      rcases (Finset.mem_filter.mp (ht h)).2 with hh | ⟨_,hh⟩
      · exact lt_irrefl _ hh
      · exact lt_irrefl _ hh
  exact Nat.cast_lt.mpr (Finset.card_lt_card h)

theorem score_inj : InjOn (score U f) (U : Set X) := by
  intro x hx y hy h
  rcases lt_trichotomy (f x) (f y) with hlt | he | hgt
  · exact ((score_lt U f hx (Or.inl hlt)).ne h).elim
  · rcases lt_trichotomy (vertexRank U x) (vertexRank U y) with hl | heq | hr
    · exact ((score_lt U f hx (Or.inr ⟨he,hl⟩)).ne h).elim
    · exact vertexRank_injOn U hx hy heq
    · exact ((score_lt U f hy (Or.inr ⟨he.symm,hr⟩)).ne h.symm).elim
  · exact ((score_lt U f hy (Or.inl hgt)).ne h.symm).elim
end Finite

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}
  {R : FixedRealization D} (O : PersistentReference.Order R.mesh)
  (S : PersistentFixed.RawSubdivision R)

def order : PersistentReference.Order S.mesh :=
  PersistentReference.Order.of_rank S.mesh
    (score (finiteVertexUnion (physicalVertex S.mesh)) (height R O)) (by
      intro i a b hab
      apply physicalVertex_injective S.mesh i
      exact score_inj _ _ (mem_finiteVertexUnion _ i a) (mem_finiteVertexUnion _ i b) hab)

theorem strict {x y : E d} (hx : x ∈ finiteVertexUnion (physicalVertex S.mesh))
    (hxy : height R O x < height R O y) :
    (order O S).rank x < (order O S).rank y :=
  score_lt _ (height R O) hx (Or.inl hxy)

/-- This applies both on all exterior chains and on protected slots
inside the transition, even if a transition simplex elsewhere has ties. -/
theorem chain (t : Fin S.mesh.n) (N : ℕ) (hN : 0 < N)
    (v : Fin d → Fin N) (σ : Equiv.Perm (Fin d))
    (he : range (S.mesh.vertices t) =
      range (macroGridCellBasis (orderedReferenceBasis R.mesh O (S.parent t)) N hN v σ)) :
    orderedReferenceBasis S.mesh (order O S) t =
      macroGridCellBasis (orderedReferenceBasis R.mesh O (S.parent t)) N hN v σ := by
  let p := S.parent t
  let L := orderedReferenceBasis R.mesh O p
  let A := macroGridCellBasis L N hN v σ
  let H := referenceHeight R.mesh O p
  let g := (order O S).rank ∘ (S.mesh.T t).forward
  have hH : StrictMono (H ∘ L) := by
    intro i j hij
    simpa only [H,L,Function.comp_apply,referenceHeight_ordered_vertex] using
      orderedPhysicalVertex_strictMono R.mesh O p hij
  have hA : StrictMono (H ∘ A) := height_grid_strictMono L H hH N hN v σ
  have hV (i : Fin (d+1)) : ∃ a, S.mesh.vertices t a = A i :=
    he.symm.subset (mem_range_self i)
  have hp (i : Fin (d+1)) : height R O ((S.mesh.T t).forward (A i)) = H (A i) := by
    obtain ⟨a,ha⟩ := hV i
    rw [S.forward_eq t]
    exact height_pullback R O p (S.referenceInto t (ha ▸ reference_vertex_mem S.mesh t a))
  have hnew : StrictMono (g ∘ A) := by
    intro i j hij
    change (order O S).rank ((S.mesh.T t).forward (A i)) <
      (order O S).rank ((S.mesh.T t).forward (A j))
    apply strict O S
    · obtain ⟨a,ha⟩ := hV i
      rw [← ha]
      exact mem_finiteVertexUnion (physicalVertex S.mesh) t a
    · rw [hp,hp]
      exact hA hij
  have hsorted : StrictMono (g ∘ orderedReferenceBasis S.mesh (order O S) t) := by
    intro i j hij
    change (order O S).rank ((S.mesh.T t).forward
      (orderedReferenceBasis S.mesh (order O S) t i)) < (order O S).rank
        ((S.mesh.T t).forward (orderedReferenceBasis S.mesh (order O S) t j))
    rw [orderedReferenceBasis_apply,orderedReferenceBasis_apply]
    exact (order O S).strictMono t hij
  have h := ordered_vertices_unique g _ _ hsorted hnew
    ((orderedReferenceBasis_range S.mesh (order O S) t).trans he)
  exact AffineBasis.ext h

end RitzPk.Completion.Geometry.PersistentReference.ReturnOrder
