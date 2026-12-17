import RitzPk.Completion.Geometry.MatchedBoundaryExtension

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Matched
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology

variable {d : ℕ}

/-- No path-crossing count is needed to determine the side of a connected
region disjoint from the actual frontier. -/
theorem preconnected_side_of_avoids_frontier
    (U : TopologicalSpace.Opens (E d)) {A : Set (E d)}
    (hA : IsPreconnected A)
    (havoid : ∀ x ∈ A, x ∉ frontier (U : Set (E d))) :
    A ⊆ (U : Set (E d)) ∨ A ⊆ (closure (U : Set (E d)))ᶜ := by
  have hcover : A ⊆ (U : Set (E d)) ∪ (closure (U : Set (E d)))ᶜ := by
    intro x hx
    by_cases hxU : x ∈ (U : Set (E d))
    · exact Or.inl hxU
    · right
      intro hxcl
      apply havoid x hx
      rw [U.isOpen.frontier_eq]
      exact ⟨hxcl,hxU⟩
  have hdisjoint : Disjoint (U : Set (E d)) (closure (U : Set (E d)))ᶜ :=
    disjoint_left.mpr (fun x hx hxc => hxc (subset_closure hx))
  exact hA.subset_or_subset U.isOpen isClosed_closure.isOpen_compl hdisjoint hcover

/-- An open regular domain with this frontier occupies exactly one of
the two connected chart sides. This theorem does not choose which one. -/
theorem exactly_one_local_side
    (U : TopologicalSpace.Opens (E d))
    (hregular : interior (closure (U : Set (E d)))=(U : Set (E d)))
    {C A B F : Set (E d)} {z : E d}
    (hC : IsOpen C) (hzC : z ∈ C) (hzF : z ∈ F)
    (hcover : C=A ∪ B ∪ F) (hF : F ⊆ frontier (U : Set (E d)))
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAavoid : ∀ x ∈ A, x ∉ frontier (U : Set (E d)))
    (hBavoid : ∀ x ∈ B, x ∉ frontier (U : Set (E d))) :
    (A ⊆ (U : Set (E d)) ∧ B ⊆ (closure (U : Set (E d)))ᶜ) ∨
      (B ⊆ (U : Set (E d)) ∧ A ⊆ (closure (U : Set (E d)))ᶜ) := by
  have hzfront := hF hzF
  have hznot : z ∉ (U : Set (E d)) := by
    rw [U.isOpen.frontier_eq] at hzfront
    exact hzfront.2
  rcases preconnected_side_of_avoids_frontier U hA hAavoid with ha | ha
  · rcases preconnected_side_of_avoids_frontier U hB hBavoid with hb | hb
    · have hclosure : C ⊆ closure (U : Set (E d)) := by
        intro x hx
        rw [hcover] at hx
        rcases hx with (hxA | hxB) | hxF
        · exact subset_closure (ha hxA)
        · exact subset_closure (hb hxB)
        · exact frontier_subset_closure (hF hxF)
      have hzint := interior_maximal hclosure hC hzC
      rw [hregular] at hzint
      exact False.elim (hznot hzint)
    · exact Or.inl ⟨ha,hb⟩
  · rcases preconnected_side_of_avoids_frontier U hB hBavoid with hb | hb
    · exact Or.inr ⟨hb,ha⟩
    · have hnot : ∀ x ∈ C, x ∉ (U : Set (E d)) := by
        intro x hx hxU
        rw [hcover] at hx
        rcases hx with (hxA | hxB) | hxF
        · exact ha hxA (subset_closure hxU)
        · exact hb hxB (subset_closure hxU)
        · have hxfront := hF hxF
          rw [U.isOpen.frontier_eq] at hxfront
          exact hxfront.2 hxU
      have hfreq : ∃ᶠ x in 𝓝 z, x ∈ (U : Set (E d)) :=
        mem_closure_iff_frequently.mp (frontier_subset_closure hzfront)
      obtain ⟨x,hxU,hxC⟩ := (hfreq.and_eventually (hC.mem_nhds hzC)).exists
      exact False.elim (hnot x hxC hxU)

/-- The common boundary has only two possible local membership patterns:
agreement, or opposite occupation away from the boundary. The original
domain's genuine chart identifies A as its interior side and B as its
exterior side. No desired agreement label is assumed. -/
theorem local_membership_alternatives
    (Ω U : TopologicalSpace.Opens (E d))
    (hregular : interior (closure (U : Set (E d)))=(U : Set (E d)))
    {C A B F : Set (E d)} {z : E d}
    (hC : IsOpen C) (hzC : z ∈ C) (hzF : z ∈ F)
    (hcover : C=A ∪ B ∪ F)
    (hFΩ : F ⊆ frontier (Ω : Set (E d)))
    (hFU : F ⊆ frontier (U : Set (E d)))
    (hA : IsPreconnected A) (hB : IsPreconnected B)
    (hAavoid : ∀ x ∈ A, x ∉ frontier (U : Set (E d)))
    (hBavoid : ∀ x ∈ B, x ∉ frontier (U : Set (E d)))
    (hAΩ : A ⊆ (Ω : Set (E d)))
    (hBΩ : B ⊆ (closure (Ω : Set (E d)))ᶜ) :
    (∀ x ∈ C, x ∈ (Ω : Set (E d)) ↔ x ∈ (U : Set (E d))) ∨
      (∀ x ∈ C \ F, x ∈ (Ω : Set (E d)) ↔ x ∉ (U : Set (E d))) := by
  rcases exactly_one_local_side U hregular hC hzC hzF hcover hFU
      hA hB hAavoid hBavoid with h | h
  · left
    intro x hx
    rw [hcover] at hx
    rcases hx with (hxA | hxB) | hxF
    · exact iff_of_true (hAΩ hxA) (h.1 hxA)
    · exact iff_of_false (fun hxΩ => hBΩ hxB (subset_closure hxΩ))
        (fun hxU => h.2 hxB (subset_closure hxU))
    · have hxΩ := hFΩ hxF
      have hxU := hFU hxF
      rw [Ω.isOpen.frontier_eq] at hxΩ
      rw [U.isOpen.frontier_eq] at hxU
      exact iff_of_false hxΩ.2 hxU.2
  · right
    intro x hx
    have hxm := hx.1
    rw [hcover] at hxm
    rcases hxm with (hxA | hxB) | hxF
    · exact iff_of_true (hAΩ hxA) (fun hxU => h.2 hxA (subset_closure hxU))
    · exact iff_of_false (fun hxΩ => hBΩ hxB (subset_closure hxΩ))
        (fun hxnotU => hxnotU (h.1 hxB))
    · exact False.elim (hx.2 hxF)

end RitzPk.Completion.Geometry.Matched
