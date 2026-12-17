import RitzPk.Completion.HighDim.PacketFramePartition
import RitzPk.Completion.HighDim.UniformCutSubordination

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzPk.AffineExpressions
open RitzPk.Completion.HighDim.SourceRelative
open scoped Classical

variable {p M : ℕ} (hp : 0 < p) (hlarge : 100*100^p < M)

def packetRootBoundaryTests (p M : ℕ) : Finset (Form (Ambient p) × Form (Ambient p)) :=
  Finset.univ.image (fun i : PacketBoundaryPlaneIndex p => (packetBoundaryForm p M i,zeroForm))

def packetCompleteBoundaryTests : Finset (Form (Ambient p) × Form (Ambient p)) :=
  packetRootBoundaryTests p M ∪ packetFrameCutTests hp hlarge

def boundarySignsPreserved (p M : ℕ) (x y : Ambient p) : Prop :=
  ∀ i : PacketBoundaryPlaneIndex p,
    ((packetBoundaryForm p M i).eval x ≤ 0 → (packetBoundaryForm p M i).eval y ≤ 0) ∧
    (0 ≤ (packetBoundaryForm p M i).eval x → 0 ≤ (packetBoundaryForm p M i).eval y)

theorem outerClosedBox_of_planes (p M : ℕ) {x : Ambient p}
    (h : ∀ i, outerPlane p i x ≤ outerLevel p M i) : x ∈ outerClosedBox p M := by
  constructor
  · intro j
    have hl := h (Sum.inl (j,false))
    have hu := h (Sum.inl (j,true))
    change -x.1 j ≤ parentWidth p M j at hl
    change x.1 j ≤ parentWidth p M j at hu
    rw [add_zero]
    exact abs_le.mpr ⟨by linarith,hu⟩
  · have hl := h (Sum.inr false)
    have hu := h (Sum.inr true)
    change -x.2 ≤ 2 at hl
    change x.2 ≤ 2 at hu
    exact ⟨by linarith,hu⟩

theorem closure_rootOpen_of_boundarySigns (hp : 0 < p) (hlarge : 100*100^p < M)
    {x y : Ambient p}
    (hx : x ∈ closure (rootOpen p M)) (hxy : boundarySignsPreserved p M x y) :
    y ∈ closure (rootOpen p M) := by
  rw [closure_rootOpen_eq hp hlarge] at hx ⊢
  refine ⟨outerClosedBox_of_planes p M (fun o => ?_),?_⟩
  · have hxform : (packetBoundaryForm p M (Sum.inl o)).eval x ≤ 0 := by
      change outerPlane p o x+(-outerLevel p M o) ≤ 0
      linarith [outerClosedBox_planes p M hx.1 o]
    have hyform := (hxy (Sum.inl o)).1 hxform
    change outerPlane p o y+(-outerLevel p M o) ≤ 0 at hyform
    linarith
  · have hnot : ¬ ∀ m, mouthPlane p m x < mouthLevel p m := by
      intro hm
      apply hx.2
      rwa [openMouth_eq_strict_planes]
    push_neg at hnot
    obtain ⟨m,hm⟩ := hnot
    have hxform : 0 ≤ (packetBoundaryForm p M (Sum.inr m)).eval x := by
      change 0 ≤ mouthPlane p m x+(-mouthLevel p m)
      linarith
    have hyform := (hxy (Sum.inr m)).2 hxform
    change 0 ≤ mouthPlane p m y+(-mouthLevel p m) at hyform
    intro hy
    rw [openMouth_eq_strict_planes] at hy
    have hym := hy m
    linarith

theorem not_rootOpen_of_boundarySigns {x y : Ambient p}
    (hx : x ∉ rootOpen p M) (hxy : boundarySignsPreserved p M x y) :
    y ∉ rootOpen p M := by
  apply (not_rootOpen_iff_weak_planes p M y).mpr
  rcases (not_rootOpen_iff_weak_planes p M x).mp hx with ⟨o,ho⟩|hm
  · left
    refine ⟨o,?_⟩
    have hxform : 0 ≤ (packetBoundaryForm p M (Sum.inl o)).eval x := by
      change 0 ≤ outerPlane p o x+(-outerLevel p M o)
      linarith
    have hyform := (hxy (Sum.inl o)).2 hxform
    change 0 ≤ outerPlane p o y+(-outerLevel p M o) at hyform
    linarith
  · right
    intro m
    have hxform : (packetBoundaryForm p M (Sum.inr m)).eval x ≤ 0 := by
      change mouthPlane p m x+(-mouthLevel p m) ≤ 0
      linarith [hm m]
    have hyform := (hxy (Sum.inr m)).1 hxform
    change mouthPlane p m y+(-mouthLevel p m) ≤ 0 at hyform
    linarith

theorem frontier_rootOpen_of_boundarySigns (hp : 0 < p) (hlarge : 100*100^p < M)
    {x y : Ambient p}
    (hx : x ∈ frontier (rootOpen p M)) (hxy : boundarySignsPreserved p M x y) :
    y ∈ frontier (rootOpen p M) := by
  rw [(rootOpen_isOpen p M).frontier_eq] at hx ⊢
  exact ⟨closure_rootOpen_of_boundarySigns hp hlarge hx.1 hxy,
    not_rootOpen_of_boundarySigns hx.2 hxy⟩

theorem complete_comparisons_root {x y : Ambient p}
    (hxy : ∀ q ∈ packetCompleteBoundaryTests hp hlarge,
      (q.1.eval x ≤ q.2.eval x → q.1.eval y ≤ q.2.eval y) ∧
      (q.2.eval x ≤ q.1.eval x → q.2.eval y ≤ q.1.eval y)) :
    boundarySignsPreserved p M x y := by
  intro i
  have hi : (packetBoundaryForm p M i,zeroForm) ∈ packetCompleteBoundaryTests hp hlarge :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  simpa only [zeroForm_eval] using hxy _ hi

theorem complete_comparisons_child {x y : Ambient p}
    (hxy : ∀ q ∈ packetCompleteBoundaryTests hp hlarge,
      (q.1.eval x ≤ q.2.eval x → q.1.eval y ≤ q.2.eval y) ∧
      (q.2.eval x ≤ q.1.eval x → q.2.eval y ≤ q.1.eval y))
    (i : Fin (childCount p M)) :
    boundarySignsPreserved p M ((childProduct hp hlarge i).symm x)
      ((childProduct hp hlarge i).symm y) := by
  intro j
  have hj : (packetChildBoundaryForm hp hlarge (i,j),zeroForm) ∈
      packetCompleteBoundaryTests hp hlarge :=
    Finset.mem_union_right _ (packetFrameCutTests_mem hp hlarge (i,j))
  simpa only [zeroForm_eval,packetChildBoundaryForm_eval] using hxy _ hj

theorem closure_frame_of_complete_comparisons {x y : Ambient p}
    (hx : x ∈ closure (packetFrameProduct hp hlarge))
    (hxy : ∀ q ∈ packetCompleteBoundaryTests hp hlarge,
      (q.1.eval x ≤ q.2.eval x → q.1.eval y ≤ q.2.eval y) ∧
      (q.2.eval x ≤ q.1.eval x → q.2.eval y ≤ q.1.eval y)) :
    y ∈ closure (packetFrameProduct hp hlarge) := by
  have hxroot : x ∈ closure (rootOpen p M) := by
    rw [closure_packetFrameProduct] at hx
    exact hx.1
  apply closed_frame_of_preserved_comparisons hp hlarge hx
    (closure_rootOpen_of_boundarySigns hp hlarge hxroot
      (complete_comparisons_root hp hlarge hxy))
  intro q hq
  exact hxy q (Finset.mem_union_right _ hq)

theorem frontier_frame_of_complete_comparisons {x y : Ambient p}
    (hx : x ∈ frontier (packetFrameProduct hp hlarge))
    (hxy : ∀ q ∈ packetCompleteBoundaryTests hp hlarge,
      (q.1.eval x ≤ q.2.eval x → q.1.eval y ≤ q.2.eval y) ∧
      (q.2.eval x ≤ q.1.eval x → q.2.eval y ≤ q.1.eval y)) :
    y ∈ frontier (packetFrameProduct hp hlarge) := by
  rw [frontier_packetFrameProduct] at hx ⊢
  rcases hx with hx|hx
  · exact Or.inl (frontier_rootOpen_of_boundarySigns hp hlarge hx
      (complete_comparisons_root hp hlarge hxy))
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hxi : (childProduct hp hlarge i).symm x ∈ frontier (rootOpen p M) := by
      obtain ⟨z,hz,rfl⟩ := hi
      simpa only [(childProduct hp hlarge i).symm_apply_apply] using hz
    have hyi := frontier_rootOpen_of_boundarySigns hp hlarge hxi
      (complete_comparisons_child hp hlarge hxy i)
    exact Or.inr (mem_iUnion.mpr ⟨i,⟨_,hyi,(childProduct hp hlarge i).apply_symm_apply y⟩⟩)

end RitzPk.PacketPacking
