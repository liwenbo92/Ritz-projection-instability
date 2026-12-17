import RitzPk.Completion.Geometry.PrismTile
import RitzMain.Geometry.SupportingFaceCover

/-!
# Extremal affine levels select literal tile faces

Aggregate every reference vertex on the level. The level can be empty
or the whole simplex. The tile chart is applied only after the reference
identity, so no affinity is required of the physical map.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Prism.Tile
open RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar Set
open scoped Classical

variable {d : ℕ} (X : Tile d)

theorem face_of_max (f : E d →ᵃ[ℝ] ℝ) (c : ℝ)
    (h : ∀ x ∈ X.T.refCell, f x ≤ c) :
    ∃ s, X.face s = X.T.forward '' {x | x ∈ X.T.refCell ∧ f x = c} := by
  let L := f.linear.toContinuousLinearMap
  have hL (x : E d) : L x = f x - f 0 := by
    change f.linear x = f x - f 0
    simpa only [vsub_eq_sub,sub_zero] using f.linearMap_vsub x 0
  have hbound (x : E d) (hx : x ∈ range X.basis) : L x ≤ c - f 0 := by
    rw [hL]
    apply sub_le_sub_right
    apply h
    rw [← X.hull]
    exact subset_convexHull ℝ _ hx
  have hlevel : {x | L x = c - f 0} = {x | f x = c} := by
    ext x
    simp only [mem_setOf_eq,hL]
    constructor <;> intro he <;> linarith
  have hcut := convexHull_inter_supporting_level (range X.basis) L (c - f 0) hbound
  rw [hlevel,X.hull] at hcut
  let s := Finset.univ.filter (fun i => f (X.basis i) = c)
  have hs : X.basis '' (s : Set (Fin (d+1))) = range X.basis ∩ {x | f x = c} := by
    ext x
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨mem_range_self i,(Finset.mem_filter.mp hi).2⟩
    · rintro ⟨⟨i,rfl⟩,hi⟩
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  refine ⟨s,?_⟩
  change X.T.forward '' convexHull ℝ (X.basis '' (s : Set (Fin (d+1)))) =
    X.T.forward '' (X.T.refCell ∩ {x | f x = c})
  rw [hs,hcut]

theorem face_of_min (f : E d →ᵃ[ℝ] ℝ) (c : ℝ)
    (h : ∀ x ∈ X.T.refCell, c ≤ f x) :
    ∃ s, X.face s = X.T.forward '' {x | x ∈ X.T.refCell ∧ f x = c} := by
  have hneg : ∀ x ∈ X.T.refCell, (-f) x ≤ -c := fun x hx => neg_le_neg (h x hx)
  obtain ⟨s,hs⟩ := X.face_of_max (-f) (-c) hneg
  have heq : {x | x ∈ X.T.refCell ∧ (-f) x = -c} = {x | x ∈ X.T.refCell ∧ f x = c} := by
    ext x
    change (x ∈ X.T.refCell ∧ -(f x) = -c) ↔ (x ∈ X.T.refCell ∧ f x = c)
    exact ⟨fun h => ⟨h.1,neg_injective h.2⟩,
      fun h => ⟨h.1,congrArg Neg.neg h.2⟩⟩
  exact ⟨s,by rwa [heq] at hs⟩

end RitzPk.Completion.Geometry.Prism.Tile
