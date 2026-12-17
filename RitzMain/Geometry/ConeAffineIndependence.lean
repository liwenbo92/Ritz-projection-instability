import RitzMain.Geometry.ExposedFaceFrustum
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
Actual affine independence when an apex is inserted into a finite simplex.

The generic apex must lie outside the actual affine span of the base vertices.
For a simplex subordinate to a nonempty proper exposed face of a body with
zero in its interior, this condition is proved from the constructed normalized
supporting functional. No full ambient affine basis, independence of a union,
cone-gluing assertion, or triangulation conclusion is an input.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.Collar
noncomputable section

section AlgebraicInsertion

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An actual apex outside the base affine span gives an independent inserted
vertex set. The result also handles an empty base. -/
theorem affineIndependent_set_insert_of_not_mem_affineSpan {S : Set E} {c : E}
    (hS : AffineIndependent ℝ ((↑) : S → E)) (hc : c ∉ affineSpan ℝ S) :
    AffineIndependent ℝ ((↑) : {x : E // x ∈ insert c S} → E) := by
  let apex : {x : E // x ∈ insert c S} := ⟨c, mem_insert c S⟩
  have hmem (j : {x : E // x ∈ insert c S}) (hj : j ≠ apex) : (j : E) ∈ S := by
    rcases j.property with h | h
    · exact False.elim (hj (Subtype.ext h))
    · exact h
  let e : {j : {x : E // x ∈ insert c S} // j ≠ apex} ↪ S := {
    toFun := fun j => ⟨j.val.val, hmem j.val j.property⟩
    inj' := by
      intro j k h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : S => (z : E)) h }
  have hothers : AffineIndependent ℝ
      (fun j : {j : {x : E // x ∈ insert c S} // j ≠ apex} => (j.val : E)) := hS.comp_embedding e
  apply AffineIndependent.affineIndependent_of_notMem_span
    (p := ((↑) : {x : E // x ∈ insert c S} → E)) (i := apex) hothers
  intro hspan
  apply hc
  apply affineSpan_mono ℝ ?_ hspan
  rintro x ⟨j, hj, rfl⟩
  exact hmem j hj

open scoped Classical in
theorem affineIndependent_finset_insert_of_not_mem_affineSpan {s : Finset E} {c : E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hc : c ∉ affineSpan ℝ (s : Set E)) :
    AffineIndependent ℝ ((↑) : {x : E // x ∈ (insert c s : Finset E)} → E) := by
  classical
  have h := affineIndependent_set_insert_of_not_mem_affineSpan (S := (s : Set E)) hs hc
  let e : {x : E // x ∈ (insert c s : Finset E)} ↪
      {x : E // x ∈ insert c (s : Set E)} := {
    toFun := fun x => ⟨x.val, by
      rcases Finset.mem_insert.mp x.property with hxc | hxs
      · exact Or.inl hxc
      · exact Or.inr hxs⟩
    inj' := by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : {x : E // x ∈ insert c (s : Set E)} => z.val) hxy }
  exact h.comp_embedding e

theorem not_mem_finset_of_not_mem_affineSpan {s : Finset E} {c : E}
    (hc : c ∉ affineSpan ℝ (s : Set E)) : c ∉ s :=
  fun h => hc (mem_affineSpan ℝ h)

open scoped Classical in
theorem card_insert_of_not_mem_affineSpan {s : Finset E} {c : E}
    (hc : c ∉ affineSpan ℝ (s : Set E)) : (insert c s : Finset E).card = s.card + 1 := by
  classical
  exact Finset.card_insert_of_notMem (not_mem_finset_of_not_mem_affineSpan hc)

open scoped Classical in
/-- The inserted independent finite simplex has its genuine affine dimension
equal to the number of original vertices, including the empty-base case. -/
theorem finrank_insert_of_affineIndependent_of_not_mem_affineSpan {s : Finset E} {c : E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hc : c ∉ affineSpan ℝ (s : Set E)) :
    Module.finrank ℝ (affineSpan ℝ (insert c s : Set E)).direction = s.card := by
  classical
  have hi := affineIndependent_finset_insert_of_not_mem_affineSpan hs hc
  have hcard : Fintype.card {x : E // x ∈ (insert c s : Finset E)} = s.card + 1 := by
    rw [Fintype.card_coe, card_insert_of_not_mem_affineSpan hc]
  have hrange : range ((↑) : {x : E // x ∈ (insert c s : Finset E)} → E) =
      insert c (s : Set E) := by
    ext x
    simp
  rw [direction_affineSpan]
  have hdim := hi.finrank_vectorSpan hcard
  rw [hrange] at hdim
  exact hdim

end AlgebraicInsertion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The zero-apex condition is a proved consequence of actual subordination
to a proper exposed face, using its constructed level-one support. -/
theorem zero_not_mem_affineSpan_of_subordinate_proper_exposed {P G : Set E}
    (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hne : G.Nonempty) (hproper : G ≠ P) {s : Finset E} (hsG : (s : Set E) ⊆ G) :
    (0 : E) ∉ affineSpan ℝ (s : Set E) := by
  obtain ⟨l, _hlne, _hlbound, hl⟩ := exists_normalized_exposing_functional h0 hG hne hproper
  have hlevel : ∀ x ∈ (s : Set E), l x = 1 := by
    intro x hx
    have hxG := hsG hx
    rw [hl] at hxG
    exact hxG.2
  have hagree : (s : Set E).EqOn l.toLinearMap.toAffineMap (AffineMap.const ℝ E (1 : ℝ)) :=
    fun x hx => hlevel x hx
  intro hz
  have h := AffineMap.eqOn_affineSpan hagree hz
  change l 0 = 1 at h
  rw [map_zero] at h
  exact zero_ne_one h

theorem zero_not_mem_finset_of_subordinate_proper_exposed {P G : Set E}
    (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hne : G.Nonempty) (hproper : G ≠ P) {s : Finset E} (hsG : (s : Set E) ⊆ G) :
    (0 : E) ∉ s :=
  not_mem_finset_of_not_mem_affineSpan
    (zero_not_mem_affineSpan_of_subordinate_proper_exposed h0 hG hne hproper hsG)

open scoped Classical in
/-- Actual prescribed boundary-face subordination gives a nondegenerate
zero-apex simplex; nondegeneracy is proved rather than supplied as cone data. -/
theorem affineIndependent_insert_zero_of_subordinate_proper_exposed {P G : Set E}
    (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hne : G.Nonempty) (hproper : G ≠ P) {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hsG : (s : Set E) ⊆ G) :
    AffineIndependent ℝ ((↑) : {x : E // x ∈ (insert (0 : E) s : Finset E)} → E) :=
  affineIndependent_finset_insert_of_not_mem_affineSpan hs
    (zero_not_mem_affineSpan_of_subordinate_proper_exposed h0 hG hne hproper hsG)

open scoped Classical in
theorem finrank_insert_zero_of_subordinate_proper_exposed {P G : Set E}
    (h0 : (0 : E) ∈ interior P) (hG : IsExposed ℝ P G)
    (hne : G.Nonempty) (hproper : G ≠ P) {s : Finset E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hsG : (s : Set E) ⊆ G) :
    Module.finrank ℝ (affineSpan ℝ (insert (0 : E) (s : Set E))).direction = s.card :=
  finrank_insert_of_affineIndependent_of_not_mem_affineSpan hs
    (zero_not_mem_affineSpan_of_subordinate_proper_exposed h0 hG hne hproper hsG)

end
end RitzMain.Geometry.Collar
