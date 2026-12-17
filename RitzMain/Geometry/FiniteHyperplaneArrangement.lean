import RitzMain.Geometry.FiniteHalfspaceCut
import RitzMain.Geometry.FrustumFaceIncidence

/-!
The actual sign cells of a finite real affine-hyperplane arrangement.
Finite vertex hulls are obtained by repeated actual halfspace clipping.
Incidence is derived from the fact that imposing an opposite constraint is
an exposed level face, and finite intersections of exposed faces are exposed.
No arrangement-coverage or arrangement-incidence oracle is an input.
-/

set_option autoImplicit false
open Set
open scoped Classical

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `true` selects the lower closed halfspace; `false` selects the upper
closed halfspace by negating its actual defining functional. -/
def halfspaceSignFunctional (l : E →L[ℝ] ℝ) (side : Bool) : E →L[ℝ] ℝ :=
  if side then l else -l

def halfspaceSignLevel (c : ℝ) (side : Bool) : ℝ := if side then c else -c

def hyperplaneSignCell {ι : Type*} [Fintype ι] (P : Set E) (l : ι → E →L[ℝ] ℝ)
    (c : ι → ℝ) (σ : ι → Bool) : Set E :=
  P ∩ {x | ∀ i, halfspaceSignFunctional (l i) (σ i) x ≤ halfspaceSignLevel (c i) (σ i)}

/-- Only genuinely nonempty sign cells are retained in the covering family. -/
def finiteHyperplaneArrangement {ι : Type*} [Fintype ι] (P : Set E) (l : ι → E →L[ℝ] ℝ)
    (c : ι → ℝ) : Set (Set E) :=
  {F | F.Nonempty ∧ F ∈ range (hyperplaneSignCell P l c)}

theorem mem_hyperplaneSignCell {ι : Type*} [Fintype ι] (P : Set E) (l : ι → E →L[ℝ] ℝ)
    (c : ι → ℝ) (σ : ι → Bool) (x : E) :
    x ∈ hyperplaneSignCell P l c σ ↔
      x ∈ P ∧ ∀ i, if σ i then l i x ≤ c i else c i ≤ l i x := by
  simp only [hyperplaneSignCell, mem_inter_iff, mem_setOf_eq]
  apply and_congr_right'
  apply forall_congr'
  intro i
  cases σ i <;> simp [halfspaceSignFunctional, halfspaceSignLevel]

theorem mem_finiteHyperplaneArrangement {ι : Type*} [Fintype ι] (P : Set E) (l : ι → E →L[ℝ] ℝ)
    (c : ι → ℝ) (F : Set E) :
    F ∈ finiteHyperplaneArrangement P l c ↔
      F.Nonempty ∧ ∃ σ : ι → Bool, hyperplaneSignCell P l c σ = F := Iff.rfl

theorem hyperplaneSignCell_subset {ι : Type*} [Fintype ι] (P : Set E) (l : ι → E →L[ℝ] ℝ)
    (c : ι → ℝ) (σ : ι → Bool) : hyperplaneSignCell P l c σ ⊆ P :=
  fun _ hx => hx.1

/-- Iterated clipping, with a finite index set rather than a supplied
finite-hull witness for any of the resulting intersections. -/
theorem finite_vertex_hull_finite_halfspaces {ι : Type*} (I : Finset ι)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) {P : Set E}
    (hpoly : ∃ V : Finset E, convexHull ℝ (V : Set E) = P) :
    ∃ V : Finset E, convexHull ℝ (V : Set E) = P ∩ {x | ∀ i ∈ I, l i x ≤ c i} := by
  induction I using Finset.induction_on with
  | empty => simpa using hpoly
  | @insert i I hi ih =>
    obtain ⟨V, hV⟩ := finite_vertex_hull_inter_halfspace ih (l i) (c i)
    refine ⟨V, hV.trans ?_⟩
    ext x
    simp only [mem_inter_iff, mem_setOf_eq, Finset.forall_mem_insert]
    tauto

theorem hyperplaneSignCell_finite_vertex_hull {ι : Type*} [Fintype ι] {P : Set E}
    (hpoly : ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (σ : ι → Bool) :
    ∃ V : Finset E, convexHull ℝ (V : Set E) = hyperplaneSignCell P l c σ := by
  simpa only [hyperplaneSignCell, Finset.mem_univ, forall_const] using
    finite_vertex_hull_finite_halfspaces (Finset.univ : Finset (ι))
      (fun i => halfspaceSignFunctional (l i) (σ i))
      (fun i => halfspaceSignLevel (c i) (σ i)) hpoly

theorem hyperplaneSignCell_convex_compact {ι : Type*} [Fintype ι] {P : Set E}
    (hpoly : ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (σ : ι → Bool) :
    Convex ℝ (hyperplaneSignCell P l c σ) ∧ IsCompact (hyperplaneSignCell P l c σ) := by
  obtain ⟨V, hV⟩ := hyperplaneSignCell_finite_vertex_hull hpoly l c σ
  rw [← hV]
  exact ⟨convex_convexHull ℝ _, V.finite_toSet.isCompact_convexHull ℝ⟩

theorem finite_finiteHyperplaneArrangement {ι : Type*} [Fintype ι] (P : Set E)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) :
    (finiteHyperplaneArrangement P l c).Finite :=
  (finite_range (hyperplaneSignCell P l c)).subset (fun _ hF => hF.2)

theorem finiteHyperplaneArrangement_nonempty {ι : Type*} [Fintype ι] (P : Set E)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) {F : Set E}
    (hF : F ∈ finiteHyperplaneArrangement P l c) : F.Nonempty := hF.1

theorem finiteHyperplaneArrangement_finite_vertex_hull {ι : Type*} [Fintype ι] {P : Set E}
    (hpoly : ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) {F : Set E}
    (hF : F ∈ finiteHyperplaneArrangement P l c) :
    ∃ V : Finset E, convexHull ℝ (V : Set E) = F := by
  obtain ⟨_hne, σ, rfl⟩ := hF
  exact hyperplaneSignCell_finite_vertex_hull hpoly l c σ

theorem finiteHyperplaneArrangement_convex_compact {ι : Type*} [Fintype ι] {P : Set E}
    (hpoly : ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) {F : Set E}
    (hF : F ∈ finiteHyperplaneArrangement P l c) : Convex ℝ F ∧ IsCompact F := by
  obtain ⟨_hne, σ, rfl⟩ := hF
  exact hyperplaneSignCell_convex_compact hpoly l c σ

/-- Every physical point chooses its own actual signs. Boundary points may
choose either closed side; no generic-position assumption is needed. -/
theorem sUnion_finiteHyperplaneArrangement {ι : Type*} [Fintype ι] (P : Set E)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) :
    ⋃₀ finiteHyperplaneArrangement P l c = P := by
  apply Subset.antisymm
  · rintro x ⟨F, ⟨_hne, σ, rfl⟩, hx⟩
    exact hx.1
  · intro x hx
    let σ : ι → Bool := fun i => decide (l i x ≤ c i)
    have hxcell : x ∈ hyperplaneSignCell P l c σ := by
      refine ⟨hx, fun i => ?_⟩
      by_cases hi : l i x ≤ c i
      · simp [σ, halfspaceSignFunctional, halfspaceSignLevel, hi]
      · have hrev : c i ≤ l i x := le_of_lt (lt_of_not_ge hi)
        simpa [σ, halfspaceSignFunctional, halfspaceSignLevel, hi] using hrev
    exact ⟨hyperplaneSignCell P l c σ, ⟨⟨x, hxcell⟩, σ, rfl⟩, hxcell⟩

/-- Adding one selected side to a set already on a specified side either
does nothing or selects the actual exposed equality level. -/
theorem isExposed_opposite_halfspace_cut (S : Set E) (l : E →L[ℝ] ℝ) (c : ℝ)
    (side other : Bool)
    (hbound : ∀ x ∈ S, halfspaceSignFunctional l side x ≤ halfspaceSignLevel c side) :
    IsExposed ℝ S (S ∩ {x | halfspaceSignFunctional l other x ≤ halfspaceSignLevel c other}) := by
  by_cases hsame : side = other
  · have hset : S ∩ {x | halfspaceSignFunctional l other x ≤ halfspaceSignLevel c other} = S := by
      apply Subset.antisymm inter_subset_left
      exact fun x hx => ⟨hx, hsame ▸ hbound x hx⟩
    rw [hset]
  · have hset : S ∩ {x | halfspaceSignFunctional l other x ≤ halfspaceSignLevel c other} =
        {x ∈ S | halfspaceSignFunctional l side x = halfspaceSignLevel c side} := by
      ext x
      constructor
      · rintro ⟨hxS, hxother⟩
        refine ⟨hxS, ?_⟩
        cases side <;> cases other <;>
          simp_all [halfspaceSignFunctional, halfspaceSignLevel] <;> linarith [hbound x hxS]
      · rintro ⟨hxS, hxeq⟩
        refine ⟨hxS, ?_⟩
        cases side <;> cases other <;>
          simp_all [halfspaceSignFunctional, halfspaceSignLevel]
    rw [hset]
    exact isExposed_level_of_le S _ _ hbound

/-- A finite intersection of actual exposed halfspace cuts is exposed,
including the empty constraint family and empty resulting face. -/
theorem isExposed_finite_halfspace_constraints {ι : Type*} (S : Set E) (I : Finset ι)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ)
    (hcuts : ∀ i ∈ I, IsExposed ℝ S (S ∩ {x | l i x ≤ c i})) :
    IsExposed ℝ S (S ∩ {x | ∀ i ∈ I, l i x ≤ c i}) := by
  revert hcuts
  induction I using Finset.induction_on with
  | empty => intro _; simpa using IsExposed.refl (𝕜 := ℝ) S
  | @insert i I hi ih =>
    intro hcuts
    have hfirst := hcuts i (Finset.mem_insert_self i I)
    have hrest := ih (fun j hj => hcuts j (Finset.mem_insert_of_mem hj))
    have hset : S ∩ {x | ∀ j ∈ insert i I, l j x ≤ c j} =
        (S ∩ {x | l i x ≤ c i}) ∩ (S ∩ {x | ∀ j ∈ I, l j x ≤ c j}) := by
      ext x
      simp only [mem_inter_iff, mem_setOf_eq, Finset.forall_mem_insert]
      tauto
    rw [hset]
    exact hfirst.inter hrest

theorem hyperplaneSignCell_inter_isExposed_left {ι : Type*} [Fintype ι] (P : Set E)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (σ τ : ι → Bool) :
    IsExposed ℝ (hyperplaneSignCell P l c σ)
      (hyperplaneSignCell P l c σ ∩ hyperplaneSignCell P l c τ) := by
  have hcuts : ∀ i ∈ (Finset.univ : Finset (ι)),
      IsExposed ℝ (hyperplaneSignCell P l c σ)
        (hyperplaneSignCell P l c σ ∩
          {x | halfspaceSignFunctional (l i) (τ i) x ≤ halfspaceSignLevel (c i) (τ i)}) := by
    intro i _
    exact isExposed_opposite_halfspace_cut _ (l i) (c i) (σ i) (τ i) (fun _ hx => hx.2 i)
  have hface := isExposed_finite_halfspace_constraints _ Finset.univ
    (fun i => halfspaceSignFunctional (l i) (τ i))
    (fun i => halfspaceSignLevel (c i) (τ i)) hcuts
  have hset : hyperplaneSignCell P l c σ ∩ hyperplaneSignCell P l c τ =
      hyperplaneSignCell P l c σ ∩ {x | ∀ i ∈ (Finset.univ : Finset (ι)),
        halfspaceSignFunctional (l i) (τ i) x ≤ halfspaceSignLevel (c i) (τ i)} := by
    ext x
    simp only [hyperplaneSignCell, mem_inter_iff, mem_setOf_eq, Finset.mem_univ, forall_const]
    tauto
  rw [hset]
  exact hface

theorem hyperplaneSignCell_inter_isExposed {ι : Type*} [Fintype ι] (P : Set E)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) (σ τ : ι → Bool) :
    IsExposed ℝ (hyperplaneSignCell P l c σ)
        (hyperplaneSignCell P l c σ ∩ hyperplaneSignCell P l c τ) ∧
      IsExposed ℝ (hyperplaneSignCell P l c τ)
        (hyperplaneSignCell P l c σ ∩ hyperplaneSignCell P l c τ) := by
  refine ⟨hyperplaneSignCell_inter_isExposed_left P l c σ τ, ?_⟩
  simpa only [inter_comm] using hyperplaneSignCell_inter_isExposed_left P l c τ σ

theorem finiteHyperplaneArrangement_inter_isExposed {ι : Type*} [Fintype ι] (P : Set E)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) {F G : Set E}
    (hF : F ∈ finiteHyperplaneArrangement P l c)
    (hG : G ∈ finiteHyperplaneArrangement P l c) :
    IsExposed ℝ F (F ∩ G) ∧ IsExposed ℝ G (F ∩ G) := by
  obtain ⟨_hneF, σ, rfl⟩ := hF
  obtain ⟨_hneG, τ, rfl⟩ := hG
  exact hyperplaneSignCell_inter_isExposed P l c σ τ

/-- Actual finite face-to-face polytopal coverage from only the original
finite vertex hull and the given finite affine-hyperplane family. -/
theorem exists_finite_face_to_face_hyperplane_arrangement {ι : Type*} [Fintype ι] {P : Set E}
    (hpoly : ∃ V : Finset E, convexHull ℝ (V : Set E) = P)
    (l : ι → E →L[ℝ] ℝ) (c : ι → ℝ) :
    ∃ C : Set (Set E), C.Finite ∧ ⋃₀ C = P ∧
      (∀ F ∈ C, F.Nonempty ∧ Convex ℝ F ∧ IsCompact F ∧
        ∃ V : Finset E, convexHull ℝ (V : Set E) = F) ∧
      (∀ F ∈ C, ∀ G ∈ C, IsExposed ℝ F (F ∩ G) ∧ IsExposed ℝ G (F ∩ G)) := by
  refine ⟨finiteHyperplaneArrangement P l c, finite_finiteHyperplaneArrangement P l c,
    sUnion_finiteHyperplaneArrangement P l c, ?_, ?_⟩
  · intro F hF
    obtain ⟨hconv, hcompact⟩ := finiteHyperplaneArrangement_convex_compact hpoly l c hF
    exact ⟨hF.1, hconv, hcompact, finiteHyperplaneArrangement_finite_vertex_hull hpoly l c hF⟩
  · exact fun _ hF _ hG => finiteHyperplaneArrangement_inter_isExposed P l c hF hG

end
end RitzMain.Geometry.Collar
