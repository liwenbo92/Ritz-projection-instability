import RitzPk.ResolvedDomainFaces
import RitzMain.Realization.EnclosingDyadicGrid

/-! Construct a finite comparison-resolving mesh from a finite sign description
of the boundary. Regular openness is used to fit interiors to the given domain. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.ResolvedDomain
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar
open AffineExpressions Completion.HighDim.SourceRelative
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}
    {tests : Finset (Form (E d) × Form (E d))}

/-- A preconnected set going from the open domain to the open exterior meets
the actual boundary. No path or local structure of the boundary is required. -/
theorem frontier_crossing {S : Set (E d)} (hpre : IsPreconnected S)
    (hin : (S ∩ (D : Set (E d))).Nonempty)
    (hout : (S ∩ (closure (D : Set (E d)))ᶜ).Nonempty) :
    ∃ z ∈ S, z ∈ frontier (D : Set (E d)) := by
  by_contra h
  have hcover : S ⊆ (D : Set (E d)) ∪ (closure (D : Set (E d)))ᶜ := by
    intro z hz
    by_cases hcl : z ∈ closure (D : Set (E d))
    · left
      by_contra hn
      exact h ⟨z,hz,hcl,fun hzi => hn (interior_subset hzi)⟩
    · exact Or.inr hcl
  obtain ⟨z,_,hzi,hzo⟩ := hpre _ _ D.isOpen isClosed_closure.isOpen_compl hcover hin hout
  exact hzo (subset_closure hzi)

/-- Along a weakly sign-preserving segment, every point other than the final
endpoint transmits its weak comparisons back to the initial point. -/
theorem segment_backwards {x y z : E d} (hxy : PreservesComparisons tests x y)
    (hz : z ∈ segment ℝ x y) (hzy : z ≠ y) : PreservesComparisons tests z x := by
  obtain ⟨a,b,ha,hb,hab,rfl⟩ := hz
  have ha' : 0 < a := lt_of_le_of_ne ha (by
    intro he
    have hb' : b = 1 := by linarith
    exact hzy (by rw [← he,zero_smul,hb',one_smul,zero_add]))
  have heval (f : Form (E d)) :
      f.eval (a • x + b • y) = a * f.eval x + b * f.eval y := by
    simp only [Form.eval, map_add, map_smul, smul_eq_mul]
    linear_combination -f.c * hab
  have hback (f g : Form (E d))
      (h : f.eval x ≤ g.eval x → f.eval y ≤ g.eval y)
      (hz : g.eval (a • x + b • y) ≤ f.eval (a • x + b • y)) : g.eval x ≤ f.eval x := by
    rw [heval,heval] at hz
    by_contra! hlt
    exact (not_lt.mpr hz) (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha')
      (mul_le_mul_of_nonneg_left (h hlt.le) hb))
  intro q hq
  exact ⟨hback q.2 q.1 (hxy q hq).2,hback q.1 q.2 (hxy q hq).1⟩

/-- The weak comparison closure of the boundary forces the same property
for the closed domain. An attempted escape would cross a boundary stratum
whose comparisons also hold at the starting interior point. -/
theorem closure_preserved
    (hfront : ∀ x ∈ frontier (D : Set (E d)), ∀ y,
      PreservesComparisons tests x y → y ∈ frontier (D : Set (E d))) :
    ∀ x ∈ closure (D : Set (E d)), ∀ y,
      PreservesComparisons tests x y → y ∈ closure (D : Set (E d)) := by
  intro x hx y hxy
  by_cases hix : x ∈ interior (D : Set (E d))
  · by_contra hny
    obtain ⟨z,hz,hzf⟩ := frontier_crossing (D := D) (convex_segment x y).isPreconnected
      ⟨x,left_mem_segment ℝ x y,interior_subset hix⟩ ⟨y,right_mem_segment ℝ x y,hny⟩
    have hzy : z ≠ y := fun h => hny (h ▸ hzf.1)
    exact (hfront z hzf x (segment_backwards hxy hz hzy)).2 hix
  · exact (hfront x ⟨hx,hix⟩ y hxy).1

/-- A single resolved-carrier extension from the empty complex suffices.
Boundary subfaces are recovered within the resulting mesh by minimization. -/
theorem exists_resolved (_hd : 2 ≤ d) (D : TopologicalSpace.Opens (E d))
    (hb : Bornology.IsBounded (D : Set (E d)))
    (hreg : (D : Set (E d)) = interior (closure (D : Set (E d))))
    (tests : Finset (Form (E d) × Form (E d)))
    (hfront : ∀ x ∈ frontier (D : Set (E d)), ∀ y,
      PreservesComparisons tests x y → y ∈ frontier (D : Set (E d))) :
    Nonempty (ResolvedDomain D tests) := by
  obtain ⟨b,hb'⟩ := exists_simplex_enclosing_bounded (closure (D : Set (E d))) hb.closure
  let W := Finset.univ.image b
  have hW : closure (D : Set (E d)) ⊆ convexHull ℝ (W : Set (E d)) := by
    rw [show (W : Set (E d)) = range b by simp [W]]
    exact hb'.trans interior_subset
  obtain ⟨K,hK,hfin,_,_,_,hu⟩ := extend_resolved_carrier W tests
    (closure (D : Set (E d))) ∅ hW (empty_subset _)
    (fun x hx y _ => closure_preserved hfront x hx y)
    (fun _ h => False.elim h) ⊥
    (by rw [_root_.Geometry.SimplicialComplex.space_bot])
    (by rw [_root_.Geometry.SimplicialComplex.faces_bot]; exact finite_empty)
    (by
      intro s hs
      rw [_root_.Geometry.SimplicialComplex.faces_bot] at hs
      exact False.elim hs)
  refine ⟨⟨⟨K,hfin,hK,?_,?_⟩,hu⟩⟩
  · intro s
    have hsub : simplicialTopCellHull K s ⊆ closure (D : Set (E d)) := by
      rw [← hK]
      exact K.convexHull_subset_space s.property.1
    exact (interior_mono hsub).trans hreg.ge
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp
      (show x ∈ K.space by rw [hK]; exact hx.1)
    obtain ⟨t,ht,_,hxt,hrep⟩ := preserving_subface K hu hs hxs
    exact ⟨t,ht,hxt,fun y hy => hfront x hx y (hrep y hy)⟩

end RitzPk.ResolvedDomain
