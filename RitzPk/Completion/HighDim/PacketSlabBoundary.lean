import RitzPk.Completion.HighDim.PacketDomain

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set

/-- The saturated outer faces and the full closed notch footprint. -/
def rootSlabProjection (p M : ℕ) : Set (Z p) :=
  {z | z ∈ rootBox p (parentWidth p M) 0 ∧
    ((∃ j, |z j|=parentWidth p M j) ∨ z ∈ notchFootprint p)}

theorem frontier_projected_mem_rootSlabProjection {p M : ℕ}
    {x : Ambient p} (hx : x ∈ frontier (rootOpen p M)) (hs : |x.2| < 2) :
    x.1 ∈ rootSlabProjection p M := by
  have hbox := closure_rootOpen_subset_outerClosedBox p M (frontier_subset_closure hx)
  have hout : x ∉ rootOpen p M := by
    rw [frontier,(rootOpen_isOpen p M).interior_eq] at hx
    exact hx.2
  refine ⟨hbox.1,?_⟩
  by_cases he : ∃ j, |x.1 j|=parentWidth p M j
  · exact Or.inl he
  · right
    by_contra hn
    apply hout
    refine ⟨?_,abs_lt.mp hs,fun h => hn h.1⟩
    intro j
    have hj : |x.1 j| ≤ parentWidth p M j := by simpa [rootBox] using hbox.1 j
    exact lt_of_le_of_ne hj (fun h => he ⟨j,h⟩)

/-- Zero height supplies a true-boundary lift of every prescribed point. -/
theorem rootSlabProjection_floor {p M : ℕ} (hp : 0 < p)
    (hlarge : 100*100^p < M) {z : Z p} (hz : z ∈ rootSlabProjection p M) :
    (z,(0 : ℝ)) ∈ frontier (rootOpen p M) := by
  have hwidth : ∀ j, |z j| ≤ parentWidth p M j :=
    fun j => by simpa [rootBox] using hz.1 j
  rw [frontier,(rootOpen_isOpen p M).interior_eq]
  refine ⟨floor_mem_root_closure hp hlarge hwidth,?_⟩
  intro hroot
  rcases hz.2 with ⟨j,hj⟩ | hn
  · exact (ne_of_lt (hroot.1 j)) hj
  · exact hroot.2.2 ⟨hn,by norm_num⟩

theorem root_boundary_slab_projection {p M : ℕ} (hp : 0 < p)
    (hlarge : 100*100^p < M) {b : ℝ} (hb : 0 ≤ b) (hb' : b < 2) :
    Prod.fst '' (frontier (rootOpen p M) ∩ {x : Ambient p | |x.2| ≤ b}) =
      rootSlabProjection p M := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,⟨hx,hs⟩,rfl⟩
    exact frontier_projected_mem_rootSlabProjection hx (hs.trans_lt hb')
  · intro z hz
    exact ⟨(z,0),⟨rootSlabProjection_floor hp hlarge hz,by simpa using hb⟩,rfl⟩

/-- The complete notch lies in the prescribed projected set, including
its non-strict outer face and its lower-dimensional edges. -/
theorem notchFootprint_subset_rootSlabProjection {p M : ℕ} (hp : 0 < p)
    (hlarge : 100*100^p < M) : notchFootprint p ⊆ rootSlabProjection p M := by
  intro z hz
  refine ⟨?_,Or.inr hz⟩
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change |z (Fin.last p)| ≤ parentWidth p M (Fin.last p)+0
    rw [parentWidth,halfWidth_last,add_zero,abs_of_nonneg (by linarith [hz.2.1])]
    exact hz.2.2
  · have hw := halfWidth_ge_four p (M : ℝ)
      (scale_small_of_large hp hlarge).2.2 i.castSucc
    change |z i.castSucc| ≤ parentWidth p M i.castSucc+0
    change 4 ≤ parentWidth p M i.castSucc at hw
    linarith [hz.1 i]

/-- This is disjointness of whole closed enlarged child boxes from the
complete projected boundary prescription, not only a vertex test. -/
theorem expanded_disjoint_rootSlabProjection {p M : ℕ} (hp : 0 < p)
    (hlarge : 100*100^p < M) (i : Fin (childCount p M)) :
    Disjoint (projectedBox p M i (2*scale M)) (rootSlabProjection p M) := by
  apply Set.disjoint_left.mpr
  intro z hz hroot
  rcases hroot.2 with ⟨j,hj⟩ | hn
  · exact (ne_of_lt (expanded_inside_parent hp hlarge i hz j)) hj
  · linarith [expanded_avoids_notch hp hlarge i hz,hn.2.1]

end RitzPk.PacketPacking
