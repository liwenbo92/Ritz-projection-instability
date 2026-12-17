import RitzPk.Completion.Geometry.MatchedBoundarySides
import Mathlib.Analysis.Normed.Module.RCLike.Real

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Matched
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology

variable {d : ℕ}

def relativeTruthGerm (S : Set (E d)) (p : E d → Prop) : Set (E d) :=
  {x | ∃ O : Set (E d), IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, y ∈ S → p y}

theorem relativeTruthGerm_isOpen (S : Set (E d)) (p : E d → Prop) :
    IsOpen (relativeTruthGerm S p) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨O,hO,hxO,hp⟩
  apply Filter.mem_of_superset (hO.mem_nhds hxO)
  intro y hy
  exact ⟨O,hO,hy,hp⟩

/-- The complement of the frontier of an open set meets every nonempty
open neighborhood. No finite boundary decomposition is needed here. -/
theorem exists_not_frontier_in_open (Ω : TopologicalSpace.Opens (E d))
    {O : Set (E d)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ y ∈ O, y ∉ frontier (Ω : Set (E d)) := by
  obtain ⟨x,hxO⟩ := hne
  by_cases hxF : x ∈ frontier (Ω : Set (E d))
  · have hfreq : ∃ᶠ y in 𝓝 x, y ∈ (Ω : Set (E d)) :=
      mem_closure_iff_frequently.mp (frontier_subset_closure hxF)
    obtain ⟨y,hyΩ,hyO⟩ := (hfreq.and_eventually (hO.mem_nhds hxO)).exists
    refine ⟨y,hyO,?_⟩
    intro hyF
    rw [Ω.isOpen.frontier_eq] at hyF
    exact hyF.2 hyΩ
  · exact ⟨x,hxO,hxF⟩

/-- A predicate locally constant on a dense set, with both labels
extending locally through all missing points, has one global label. -/
theorem truth_of_local_dichotomy
    (S : Set (E d)) (p : E d → Prop)
    (hdense : ∀ O : Set (E d), IsOpen O → O.Nonempty → (O ∩ S).Nonempty)
    (hlocal : ∀ x : E d, x ∈ relativeTruthGerm S p ∪
      relativeTruthGerm S (fun y => ¬p y))
    (htrue : (relativeTruthGerm S p).Nonempty) :
    ∀ y ∈ S, p y := by
  have hdisjoint : Disjoint (relativeTruthGerm S p)
      (relativeTruthGerm S (fun y => ¬p y)) := by
    apply disjoint_left.mpr
    rintro x ⟨O,hO,hxO,hp⟩ ⟨V,hV,hxV,hnp⟩
    obtain ⟨y,hyOV,hyS⟩ := hdense (O ∩ V) (hO.inter hV) ⟨x,hxO,hxV⟩
    exact hnp y hyOV.2 hyS (hp y hyOV.1 hyS)
  have hcover : (Set.univ : Set (E d)) ⊆
      relativeTruthGerm S p ∪ relativeTruthGerm S (fun y => ¬p y) :=
    fun x _ => hlocal x
  rcases isPreconnected_univ.subset_or_subset
      (relativeTruthGerm_isOpen S p)
      (relativeTruthGerm_isOpen S (fun y => ¬p y)) hdisjoint hcover with h | h
  · intro y hy
    obtain ⟨O,_hO,hyO,hp⟩ := h (Set.mem_univ y)
    exact hp y hyO hy
  · obtain ⟨x,hx⟩ := htrue
    exact False.elim (Set.disjoint_left.mp hdisjoint hx (h (Set.mem_univ x)))

theorem local_membership_constant_off_frontier
    (Ω : TopologicalSpace.Opens (E d)) {x : E d}
    (hx : x ∉ frontier (Ω : Set (E d))) :
    ∃ O : Set (E d), IsOpen O ∧ x ∈ O ∧
      ∀ y ∈ O, y ∈ (Ω : Set (E d)) ↔ x ∈ (Ω : Set (E d)) := by
  by_cases hxΩ : x ∈ (Ω : Set (E d))
  · exact ⟨Ω,Ω.isOpen,hxΩ,fun y hy => iff_of_true hy hxΩ⟩
  · have hxcl : x ∉ closure (Ω : Set (E d)) := by
      intro hcl
      apply hx
      rw [Ω.isOpen.frontier_eq]
      exact ⟨hcl,hxΩ⟩
    refine ⟨(closure (Ω : Set (E d)))ᶜ,isClosed_closure.isOpen_compl,hxcl,?_⟩
    intro y hy
    exact iff_of_false (fun hyΩ => hy (subset_closure hyΩ)) hxΩ

/-- Common-frontier equality follows from unordered local side labels
and an actual common exterior point. The conclusion is not a premise of
the extension or of the local side lemma. -/
theorem domain_eq_of_local_side_alternatives
    (Ω U : TopologicalSpace.Opens (E d))
    (hfront : frontier (Ω : Set (E d))=frontier (U : Set (E d)))
    (hlocal : ∀ x ∈ frontier (Ω : Set (E d)),
      ∃ O : Set (E d), IsOpen O ∧ x ∈ O ∧
        ((∀ y ∈ O \ frontier (Ω : Set (E d)),
          y ∈ (Ω : Set (E d)) ↔ y ∈ (U : Set (E d))) ∨
         (∀ y ∈ O \ frontier (Ω : Set (E d)),
          y ∈ (Ω : Set (E d)) ↔ y ∉ (U : Set (E d)))))
    (hexterior : ∃ x : E d, x ∉ closure (Ω : Set (E d)) ∧
      x ∉ closure (U : Set (E d))) : (Ω : Set (E d))=(U : Set (E d)) := by
  classical
  let S : Set (E d) := (frontier (Ω : Set (E d)))ᶜ
  let p : E d → Prop := fun y => y ∈ (Ω : Set (E d)) ↔ y ∈ (U : Set (E d))
  have hdense : ∀ O : Set (E d), IsOpen O → O.Nonempty → (O ∩ S).Nonempty := by
    intro O hO hne
    obtain ⟨y,hyO,hyF⟩ := exists_not_frontier_in_open Ω hO hne
    exact ⟨y,hyO,hyF⟩
  have hlocalAll : ∀ x : E d, x ∈ relativeTruthGerm S p ∪
      relativeTruthGerm S (fun y => ¬p y) := by
    intro x
    by_cases hxF : x ∈ frontier (Ω : Set (E d))
    · obtain ⟨O,hO,hxO,hpat⟩ := hlocal x hxF
      rcases hpat with hpat | hpat
      · exact Or.inl ⟨O,hO,hxO,fun y hyO hyS => hpat y ⟨hyO,hyS⟩⟩
      · right
        refine ⟨O,hO,hxO,?_⟩
        intro y hyO hyS hyp
        have hop := hpat y ⟨hyO,hyS⟩
        change (y ∈ (Ω : Set (E d)) ↔ y ∈ (U : Set (E d))) at hyp
        tauto
    · obtain ⟨A,hA,hxA,hApat⟩ := local_membership_constant_off_frontier Ω hxF
      have hxFU : x ∉ frontier (U : Set (E d)) := by simpa only [← hfront] using hxF
      obtain ⟨B,hB,hxB,hBpat⟩ := local_membership_constant_off_frontier U hxFU
      by_cases hxp : p x
      · left
        refine ⟨A ∩ B,hA.inter hB,⟨hxA,hxB⟩,?_⟩
        intro y hy _hyS
        exact (hApat y hy.1).trans (hxp.trans (hBpat y hy.2).symm)
      · right
        refine ⟨A ∩ B,hA.inter hB,⟨hxA,hxB⟩,?_⟩
        intro y hy _hyS hyp
        apply hxp
        exact (hApat y hy.1).symm.trans (hyp.trans (hBpat y hy.2))
  have htrue : (relativeTruthGerm S p).Nonempty := by
    obtain ⟨x,hxΩ,hxU⟩ := hexterior
    refine ⟨x,(closure (Ω : Set (E d)))ᶜ ∩ (closure (U : Set (E d)))ᶜ,
      isClosed_closure.isOpen_compl.inter isClosed_closure.isOpen_compl,
      ⟨hxΩ,hxU⟩,?_⟩
    intro y hy _hyS
    exact iff_of_false (fun hyΩ => hy.1 (subset_closure hyΩ))
      (fun hyU => hy.2 (subset_closure hyU))
  have hp := truth_of_local_dichotomy S p hdense hlocalAll htrue
  ext x
  by_cases hxF : x ∈ frontier (Ω : Set (E d))
  · have hxU : x ∈ frontier (U : Set (E d)) := hfront ▸ hxF
    rw [Ω.isOpen.frontier_eq] at hxF
    rw [U.isOpen.frontier_eq] at hxU
    exact iff_of_false hxF.2 hxU.2
  · exact hp x hxF

/-- Boundedness supplies an actual common exterior witness. -/
theorem bounded_common_exterior (hd : 2 ≤ d)
    {Ω U : Set (E d)} (hΩ : Bornology.IsBounded Ω) (hU : Bornology.IsBounded U) :
    ∃ x : E d, x ∉ closure Ω ∧ x ∉ closure U := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨R,hR,hbound⟩ := (hΩ.closure.union hU.closure).exists_pos_norm_le
  obtain ⟨x,hx⟩ := exists_norm_eq (E d) (show 0 ≤ R+1 by linarith)
  refine ⟨x,?_,?_⟩
  · intro hxΩ
    have h := hbound x (Or.inl hxΩ)
    rw [hx] at h
    linarith
  · intro hxU
    have h := hbound x (Or.inr hxU)
    rw [hx] at h
    linarith

end RitzPk.Completion.Geometry.Matched
