import RitzPk.Completion.HighDim.Coordinates
import RitzPk.Completion.HighDim.PacketFramePaths

/-!
# Literal adapters to the preserved packet placement

The recovered signed Euclidean rotation and closed-child packing are
identified with the current all-degree parameters coordinate by coordinate.
The parent, notch, complete ports, child count and center row are unchanged.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev
open scoped BigOperators Topology

namespace PacketParameters
variable {n k : ℕ} (p : PacketParameters (n+2) k)

include p in
theorem packing_dimension : 0 < n := by have := p.dimension; omega

theorem packing_large : 100*100^n < p.M := by
  have h := p.large
  have he : 100^(n+2+2) = 100^n*100000000 := by
    have hn : n+2+2 = n+4 := by omega
    rw [hn,pow_add]
    norm_num
  rw [he] at h
  have hpw : 0 < (100 : ℕ)^n := pow_pos (by decide) _
  nlinarith

@[simp] theorem packing_tangentialIndex (j : Fin (n+1)) :
    tangentialIndex (d := n+2) j = j.castSucc := Fin.ext rfl

@[simp] theorem packing_normalIndex : p.normalIndex = Fin.last (n+1) := by
  apply Fin.ext
  simp [normalIndex]

@[simp] theorem packing_halfWidth (j : Fin (n+1)) :
    p.halfWidth j = PacketPacking.parentWidth n p.M j := by
  simp [halfWidth,PacketPacking.parentWidth,PacketPacking.halfWidth]

@[simp] theorem packing_childCount : p.childCount = PacketPacking.childCount n p.M := by
  simp [childCount,PacketPacking.childCount]

/-- All original indices are retained, in their original order. -/
def packingChildEquiv : Fin p.childCount ≃ Fin (PacketPacking.childCount n p.M) :=
  finCongr p.packing_childCount

@[simp] theorem packingChildEquiv_val (j : Fin p.childCount) :
    (p.packingChildEquiv j).val = j.val := rfl

/-- The old and new notch descriptions agree even at the open mouth. -/
theorem packing_notch (x : E (n+2)) : x ∈ p.notch ↔
    (PacketPacking.splitCoord n x).1 ∈ PacketPacking.notchFootprint n ∧
      (PacketPacking.splitCoord n x).2 ∈ Icc (0 : ℝ) 1 := by
  have hn : p.normalCoordinate x = x (Fin.last (n+1)) := by
    simp [normalCoordinate]
  constructor
  · rintro ⟨hs0,hs1,hz⟩
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · intro j
      have hj : j.castSucc.val+1 ≠ n+2-1 := by have := j.isLt; simp; omega
      simpa only [PacketPacking.splitCoord,packing_tangentialIndex,hj,if_false] using hz j.castSucc
    · have hj : (Fin.last n).val+1 = n+2-1 := by simp
      simpa [PacketPacking.splitCoord,packing_tangentialIndex,hj] using hz (Fin.last n)
    · simpa [PacketPacking.splitCoord,hn] using hs0
    · simpa [PacketPacking.splitCoord,hn] using hs1
  · rintro ⟨⟨hz,hl⟩,hs0,hs1⟩
    refine ⟨?_,?_,?_⟩
    · simpa [PacketPacking.splitCoord,hn] using hs0
    · simpa [PacketPacking.splitCoord,hn] using hs1
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [packing_tangentialIndex,PacketPacking.splitCoord] using hl
      · have hi : i.castSucc.val+1 ≠ n+2-1 := by have := i.isLt; simp; omega
        simpa only [packing_tangentialIndex,PacketPacking.splitCoord,hi,if_false] using hz i

/-- Equality of the actual open parent, not only its carrier or hull. -/
theorem packing_parent : p.parentSet = PacketPacking.physicalRoot n p.M := by
  ext x
  change (((∀ j, |x (tangentialIndex j)| < p.halfWidth j) ∧
    |p.normalCoordinate x| < 2) ∧ x ∉ p.notch) ↔
      ((∀ j, |x j.castSucc| < PacketPacking.parentWidth n p.M j) ∧
        x (Fin.last (n+1)) ∈ Ioo (-2 : ℝ) 2 ∧
        ¬ ((PacketPacking.splitCoord n x).1 ∈ PacketPacking.notchFootprint n ∧
          x (Fin.last (n+1)) ∈ Icc (0 : ℝ) 1))
  simp only [packing_tangentialIndex,packing_halfWidth,normalCoordinate,
    packing_normalIndex,abs_lt,packing_notch,PacketPacking.splitCoord]
  exact and_assoc

/-- Reuse the existing isometry after proving its literal current formula. -/
theorem packing_rotation (x : E (n+2)) :
    PacketPacking.rotate n x = p.rotationFormula x := by
  have hn := p.packing_dimension
  ext i
  change PacketPacking.coordSign n i*x (PacketPacking.cyclicIndex n i) = _
  simp only [rotationFormula]
  by_cases hnormal : i.val = n+2-1
  · have hi : i.val ≠ 0 := by omega
    have hi1 : i.val ≠ 1 := by omega
    simp [hnormal,PacketPacking.coordSign,PacketPacking.cyclicIndex,hi,hi1]
  · by_cases hzero : i.val = 0
    · simp [hnormal,hzero,PacketPacking.coordSign,PacketPacking.cyclicIndex]
    · by_cases hone : i.val = 1
      · have he : (⟨i.val-1,by have := i.isLt; omega⟩ : Fin (n+2)) = 0 := by
          apply Fin.ext; simp [hone]
        simp [hnormal,hzero,hone,PacketPacking.coordSign,PacketPacking.cyclicIndex,hn,he,hn.ne']
      · have hneq : i.val ≠ n+1 := by omega
        simp [hnormal,hzero,hone,PacketPacking.coordSign,PacketPacking.cyclicIndex,hneq]

/-- Actual child similarity with the old, verified Euclidean norm. -/
def placedChild (j : Fin p.childCount) : ChildSimilarity (n+2) :=
  PacketPacking.physicalChild p.packing_dimension p.packing_large (p.packingChildEquiv j)

@[simp] theorem placedChild_ratio (j : Fin p.childCount) :
    (p.placedChild j).ratio = p.ratio := rfl

@[simp] theorem placedChild_rotation (j : Fin p.childCount) (x : E (n+2)) :
    (p.placedChild j).rotation x = p.rotationFormula x := p.packing_rotation x

@[simp] theorem placedChild_translation (j : Fin p.childCount) :
    (p.placedChild j).translation = p.childCenter j := by
  ext i
  refine Fin.lastCases ?_ (fun a => ?_) i
  · have hn : n+1 ≠ 0 := by omega
    simp [placedChild,PacketPacking.physicalChild,PacketPacking.joinCoord,childCenter,hn]
  · have he : a.val = 0 ↔ a = 0 := ⟨fun e => Fin.ext e,fun e => by rw [e]; rfl⟩
    simp [placedChild,PacketPacking.physicalChild,PacketPacking.joinCoord,
      PacketPacking.center,PacketPacking.scale,childCenter,ratio,
      he,p.packing_childCount]

/-- Whole closed-child containment is transferred through the exact
parent identity and the bijection of all child labels. -/
theorem placedChild_interior (j : Fin p.childCount) :
    (p.placedChild j).apply '' closure p.parentSet ⊆ p.parentSet := by
  rw [p.packing_parent]
  exact PacketPacking.childInterior_physical p.packing_dimension p.packing_large _

theorem placedChild_disjoint : Pairwise (fun i j : Fin p.childCount => Disjoint
    ((p.placedChild i).apply '' closure p.parentSet)
    ((p.placedChild j).apply '' closure p.parentSet)) := by
  intro i j hij
  rw [p.packing_parent]
  exact PacketPacking.childDisjoint_physical p.packing_dimension p.packing_large
    (p.packingChildEquiv.injective.ne hij)

theorem parent_isOpen : IsOpen p.parentSet := by
  rw [p.packing_parent]
  exact PacketPacking.physicalRoot_isOpen n p.M

theorem parent_bounded : Bornology.IsBounded p.parentSet := by
  rw [p.packing_parent]
  exact PacketPacking.physicalRoot_bounded n p.M

theorem parent_nonempty : p.parentSet.Nonempty := by
  rw [p.packing_parent]
  exact PacketPacking.physicalRoot_nonempty p.packing_dimension p.packing_large

/-- Every closed original port lies on the literal parent frontier,
including its mouth edge. The proof does not sample finitely many nodes. -/
theorem placed_port_boundary (a : Fin 2) : p.port a ⊆ frontier p.parentSet := by
  intro x hx
  have hwidth (j : Fin (n+1)) : 4 ≤ PacketPacking.parentWidth n p.M j :=
    PacketPacking.halfWidth_ge_four n (p.M : ℝ)
      (PacketPacking.scale_small_of_large p.packing_dimension p.packing_large).2.2 j
  have hc : |portCenter a| = 1 := by unfold portCenter; split_ifs <;> norm_num
  have hcoord (j : Fin (n+1)) (hj : j.val = 0) : |x j.castSucc| ≤ 9/8 := by
    have h := hx.2 j
    simp only [hj,if_true,packing_tangentialIndex] at h
    calc
      _ = |(x j.castSucc-portCenter a)+portCenter a| := by rw [sub_add_cancel]
      _ ≤ |x j.castSucc-portCenter a|+|portCenter a| := abs_add_le _ _
      _ ≤ 9/8 := by rw [hc]; linarith
  have hz : ∀ j : Fin (n+1), |x j.castSucc| ≤ PacketPacking.parentWidth n p.M j := by
    intro j
    by_cases hzero : j.val = 0
    · exact (hcoord j hzero).trans (by linarith [hwidth j])
    · have h := hx.2 j
      simp only [hzero,if_false,packing_tangentialIndex] at h
      by_cases hlast : j.val+1 = n+2-1
      · simp only [hlast,if_true] at h
        have hb : |x j.castSucc| ≤ 4 := abs_le.mpr ⟨by linarith [h.1],h.2⟩
        exact hb.trans (hwidth j)
      · simp only [hlast,if_false] at h
        exact h.trans (by linarith [hwidth j])
  have hnotch : (PacketPacking.splitCoord n x).1 ∈ PacketPacking.notchFootprint n := by
    refine ⟨?_,?_⟩
    · intro j
      have hlast : j.castSucc.val+1 ≠ n+2-1 := by have := j.isLt; simp; omega
      by_cases hzero : j.castSucc.val = 0
      · exact (hcoord j.castSucc hzero).trans (by norm_num)
      · have h := hx.2 j.castSucc
        simp only [hzero,hlast,if_false,packing_tangentialIndex] at h
        exact h.trans (by norm_num)
    · have hn : (Fin.last n).val ≠ 0 := by have := p.packing_dimension; simp; omega
      have h := hx.2 (Fin.last n)
      simpa [packing_tangentialIndex,hn,PacketPacking.splitCoord] using
        (show 2 ≤ x (Fin.last n).castSucc ∧ x (Fin.last n).castSucc ≤ 4 from by
          rw [if_neg hn,if_pos (show (Fin.last n).val+1 = n+2-1 by simp),packing_tangentialIndex] at h
          exact ⟨by linarith [h.1],h.2⟩)
  have hs : (PacketPacking.splitCoord n x).2 = 0 := by
    simpa [normalCoordinate,PacketPacking.splitCoord] using hx.1
  have hf := PacketPacking.floor_mem_root_frontier p.packing_dimension p.packing_large
    (z := (PacketPacking.splitCoord n x).1) hz hnotch
  have himage : (PacketPacking.coordHomeomorph n).symm '' PacketPacking.rootOpen n p.M =
      PacketPacking.physicalRoot n p.M := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      change PacketPacking.splitCoord n (PacketPacking.joinCoord n z) ∈ PacketPacking.rootOpen n p.M
      rwa [PacketPacking.split_join]
    · intro hy
      exact ⟨PacketPacking.splitCoord n y,hy,PacketPacking.join_split n y⟩
  rw [p.packing_parent,← himage,← (PacketPacking.coordHomeomorph n).symm.image_frontier]
  refine ⟨PacketPacking.splitCoord n x,?_,PacketPacking.join_split n x⟩
  simpa only [← hs,Prod.mk.eta] using hf

/-- The actual open frame with all literal placed children removed. -/
def placedFrameSet : Set (E (n+2)) :=
  p.parentSet \ ⋃ j, (p.placedChild j).apply '' closure p.parentSet

theorem placedFrame_eq : p.placedFrameSet =
    PacketPacking.packetFrame p.packing_dimension p.packing_large := by
  unfold placedFrameSet
  rw [p.packing_parent]
  have he : (⋃ j : Fin p.childCount,
      (p.placedChild j).apply '' closure (PacketPacking.physicalRoot n p.M)) =
      ⋃ i : Fin (PacketPacking.childCount n p.M),
        (PacketPacking.physicalChild p.packing_dimension p.packing_large i).apply ''
          closure (PacketPacking.physicalRoot n p.M) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨p.packingChildEquiv j,hj⟩
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨p.packingChildEquiv.symm i,?_⟩
      simpa only [placedChild,Equiv.apply_symm_apply] using hi
  rw [he]
  rfl

theorem placedFrame_isOpen : IsOpen p.placedFrameSet := by
  rw [p.placedFrame_eq]
  exact PacketPacking.packetFrame_isOpen p.packing_dimension p.packing_large

theorem placedFrame_connected : IsConnected p.placedFrameSet := by
  rw [p.placedFrame_eq]
  exact PacketPacking.packetFrame_connected p.packing_dimension p.packing_large

end PacketParameters
end RitzPk.Completion.HighDim
