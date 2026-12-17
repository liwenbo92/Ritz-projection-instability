import RitzPk.Completion.HighDim.PacketBoundaryComparisons
import RitzMain.Geometry.CollarLayerGeometry

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim.SourceRelative
open scoped Pointwise Classical

def innerCollarOuter (p M : ℕ) : Set (Ambient p) := (2 : ℝ) • outerClosedBox p M

def packetInnerCollar (p M : ℕ) : Set (Ambient p) :=
  interior (innerCollarOuter p M) \ closure (rootOpen p M)

theorem outerClosedBox_zero_mem_interior {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) :
    (0 : Ambient p) ∈ interior (outerClosedBox p M) := by
  rw [outerClosedBox_interior]
  constructor
  · intro j
    have h := halfWidth_ge_four p (M : ℝ) (scale_small_of_large hp hlarge).2.2 j
    change 4 ≤ parentWidth p M j at h
    change |(0 : ℝ)| < parentWidth p M j
    rw [abs_zero]
    linarith
  · norm_num

theorem innerCollarOuter_finite_vertex_hull {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) :
    ∃ W : Finset (Ambient p), convexHull ℝ (W : Set (Ambient p))=innerCollarOuter p M := by
  obtain ⟨V,hV⟩ := outerClosedBox_finite_vertex_hull hp hlarge
  exact ⟨scaledPolytopeVertices 2 V,by rw [convexHull_scaledPolytopeVertices,hV] <;> rfl⟩

theorem innerCollarOuter_zero_mem_interior {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) :
    (0 : Ambient p) ∈ interior (innerCollarOuter p M) :=
  zero_mem_interior_smul_set (outerClosedBox_zero_mem_interior hp hlarge) 2 (by norm_num)

theorem innerCollarOuter_convex {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) : Convex ℝ (innerCollarOuter p M) := by
  obtain ⟨W,hW⟩ := innerCollarOuter_finite_vertex_hull hp hlarge
  rw [← hW]
  exact convex_convexHull ℝ _

theorem innerCollarOuter_isCompact {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) : IsCompact (innerCollarOuter p M) := by
  obtain ⟨W,hW⟩ := innerCollarOuter_finite_vertex_hull hp hlarge
  rw [← hW]
  exact W.finite_toSet.isCompact_convexHull ℝ

theorem root_closure_inside_innerCollarOuter {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) :
    closure (rootOpen p M) ⊆ interior (innerCollarOuter p M) := by
  obtain ⟨V,hV⟩ := outerClosedBox_finite_vertex_hull hp hlarge
  have hconv : Convex ℝ (outerClosedBox p M) := by
    rw [← hV]
    exact convex_convexHull ℝ _
  intro x hx
  change x ∈ interior ((2 : ℝ) • outerClosedBox p M)
  rw [interior_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨(1/2 : ℝ) • x,half_smul_subset_interior hconv
    (outerClosedBox_zero_mem_interior hp hlarge)
    ⟨x,closure_rootOpen_subset_outerClosedBox p M hx,rfl⟩,?_⟩
  norm_num [smul_smul]

theorem closure_interior_innerCollarOuter {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) :
    closure (interior (innerCollarOuter p M))=innerCollarOuter p M := by
  rw [(innerCollarOuter_convex hp hlarge).closure_interior_eq_closure_of_nonempty_interior
    ⟨0,innerCollarOuter_zero_mem_interior hp hlarge⟩,
    (innerCollarOuter_isCompact hp hlarge).isClosed.closure_eq]

theorem packetInnerCollar_isOpen (p M : ℕ) : IsOpen (packetInnerCollar p M) :=
  isOpen_interior.sdiff isClosed_closure

theorem closure_packetInnerCollar {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) :
    closure (packetInnerCollar p M)=innerCollarOuter p M \ rootOpen p M := by
  rw [packetInnerCollar,closure_sdiff_closed_inside isOpen_interior isClosed_closure
    (root_closure_inside_innerCollarOuter hp hlarge),closure_interior_innerCollarOuter hp hlarge,
    rootOpen_regularOpen]

theorem packetInnerCollar_regularOpen {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) :
    interior (closure (packetInnerCollar p M))=packetInnerCollar p M := by
  rw [closure_packetInnerCollar hp hlarge]
  change interior (innerCollarOuter p M ∩ (rootOpen p M)ᶜ)=_
  rw [interior_inter,interior_compl] <;> rfl

theorem frontier_packetInnerCollar {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) :
    frontier (packetInnerCollar p M)=frontier (rootOpen p M) ∪ frontier (innerCollarOuter p M) := by
  rw [(packetInnerCollar_isOpen p M).frontier_eq,closure_packetInnerCollar hp hlarge]
  ext x
  constructor
  · rintro ⟨⟨hxQ,hxroot⟩,hxcollar⟩
    by_cases hxint : x ∈ interior (innerCollarOuter p M)
    · left
      rw [(rootOpen_isOpen p M).frontier_eq]
      refine ⟨?_,hxroot⟩
      by_contra hxclosed
      exact hxcollar ⟨hxint,hxclosed⟩
    · exact Or.inr ⟨subset_closure hxQ,hxint⟩
  · rintro (hx|hx)
    · rw [(rootOpen_isOpen p M).frontier_eq] at hx
      exact ⟨⟨interior_subset (root_closure_inside_innerCollarOuter hp hlarge hx.1),hx.2⟩,
        fun h => h.2 hx.1⟩
    · have hxQ : x ∈ innerCollarOuter p M := by
        simpa only [(innerCollarOuter_isCompact hp hlarge).isClosed.closure_eq] using hx.1
      refine ⟨⟨hxQ,?_⟩,fun h => hx.2 h.1⟩
      intro hxroot
      exact hx.2 (root_closure_inside_innerCollarOuter hp hlarge (subset_closure hxroot))

end RitzPk.PacketPacking
