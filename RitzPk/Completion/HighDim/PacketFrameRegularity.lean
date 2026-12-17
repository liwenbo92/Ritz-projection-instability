import RitzPk.Completion.HighDim.PacketFrameCoordinates
import Mathlib.Topology.Constructions

noncomputable section
set_option autoImplicit false
namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev
open scoped Topology

/-- Taking the interior of the actual outer closed box restores every
strict coordinate inequality. This is only a bounding-box calculation. -/
theorem outerClosedBox_interior (p M : ℕ) :
    interior (outerClosedBox p M) = outerBox p M := by
  have hbox : rootBox p (parentWidth p M) 0 =
      (Set.univ : Set (Fin (p+1))).pi
        (fun j => Icc (-parentWidth p M j) (parentWidth p M j)) := by
    ext z
    simp only [rootBox,Set.mem_setOf_eq,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Icc,abs_le,add_zero]
  rw [outerClosedBox,hbox,interior_prod_eq,
    interior_pi_set (Set.finite_univ : (Set.univ : Set (Fin (p+1))).Finite)]
  ext x
  simp [outerBox,Set.mem_pi,interior_Icc,abs_lt]

/-- Complete closed notch points, including all mouth edges, are limits
of the actual open mouth. The upper tangential endpoint is deliberately
not imposed on `openMouth`. -/
theorem closedNotch_mem_closure_openMouth {p : ℕ} {x : Ambient p}
    (hx : x.1 ∈ notchFootprint p ∧ x.2 ∈ Icc (0 : ℝ) 1) :
    x ∈ closure (openMouth p) := by
  let a : Ambient p := (Fin.snoc (fun _ : Fin p => (0 : ℝ)) 3,(1/2 : ℝ))
  let f : ℝ → Ambient p := fun t => (1-t) • x+t • a
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hm : MapsTo f (Ioo (0 : ℝ) 1) (openMouth p) := by
    intro t ht
    have h1 : 0 ≤ 1-t := sub_nonneg.mpr ht.2.le
    refine ⟨?_,?_,?_,?_⟩
    · change 0 < (1-t)*x.2+t*(1/2)
      have hnonneg := mul_nonneg h1 hx.2.1
      nlinarith [ht.1]
    · change (1-t)*x.2+t*(1/2) < 1
      have hupper := mul_le_mul_of_nonneg_left hx.2.2 h1
      nlinarith [ht.1]
    · intro j
      change |(1-t)*x.1 j.castSucc+
        t*(Fin.snoc (α := fun _ => ℝ) (fun _ : Fin p => (0 : ℝ)) 3 j.castSucc)| < 2
      simp only [Fin.snoc_castSucc,mul_zero,add_zero,abs_mul,abs_of_nonneg h1]
      calc
        (1-t)*|x.1 j.castSucc| ≤ (1-t)*2 :=
          mul_le_mul_of_nonneg_left (hx.1.1 j) h1
        _ < 2 := by linarith [ht.1]
    · change 2 < (1-t)*x.1 (Fin.last p)+
        t*(Fin.snoc (α := fun _ => ℝ) (fun _ : Fin p => (0 : ℝ)) 3 (Fin.last p))
      simp only [Fin.snoc_last]
      have hlower := mul_le_mul_of_nonneg_left hx.1.2.1 h1
      nlinarith [ht.1]
  have hz : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl,by norm_num⟩
  simpa [f] using hm.closure hf hz

/-- The literal notched root is regular open. This geometric identity
does not require the large-packing parameter assumptions. -/
theorem rootOpen_regularOpen (p M : ℕ) :
    interior (closure (rootOpen p M)) = rootOpen p M := by
  apply Subset.antisymm
  · intro x hx
    have hb : x ∈ outerBox p M := by
      rw [← outerClosedBox_interior p M]
      exact interior_mono (closure_rootOpen_subset_outerClosedBox p M) hx
    refine ⟨hb.1,abs_lt.mp hb.2,?_⟩
    intro hnotch
    have hdis : Disjoint (interior (closure (rootOpen p M))) (openMouth p) := by
      apply Set.disjoint_left.mpr
      intro y hy hym
      exact Set.disjoint_left.mp (closure_rootOpen_disjoint_openMouth p M)
        (interior_subset hy) hym
    exact Set.disjoint_left.mp (hdis.closure_right isOpen_interior) hx
      (closedNotch_mem_closure_openMouth hnotch)
  · exact (rootOpen_isOpen p M).subset_interior_closure

/-- Removing the complete closed children preserves regular openness.
Their boundaries cannot fill back in: each child is the closure of its
actual open homeomorphic image, disjoint from the open frame. -/
theorem packetFrameProduct_regularOpen {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) :
    interior (closure (packetFrameProduct hp hlarge)) =
      packetFrameProduct hp hlarge := by
  have hframe : IsOpen (packetFrameProduct hp hlarge) := by
    rw [← packetFrame_split_image hp hlarge]
    exact (coordHomeomorph p).isOpenMap _ (packetFrame_isOpen hp hlarge)
  apply Subset.antisymm
  · intro x hx
    have hroot : x ∈ rootOpen p M := by
      rw [← rootOpen_regularOpen p M]
      exact interior_mono (closure_mono
        (show packetFrameProduct hp hlarge ⊆ rootOpen p M from fun _ hy => hy.1)) hx
    refine ⟨hroot,?_⟩
    intro hchildren
    obtain ⟨i,hi⟩ := mem_iUnion.mp hchildren
    let U : Set (Ambient p) := childProduct hp hlarge i '' rootOpen p M
    have hU : IsOpen U := (childProduct hp hlarge i).isOpenMap _ (rootOpen_isOpen p M)
    have hUC : closure U = closedChildProduct hp hlarge i := by
      exact ((childProduct hp hlarge i).image_closure (rootOpen p M)).symm
    have hdis : Disjoint (packetFrameProduct hp hlarge) U := by
      apply Set.disjoint_left.mpr
      intro y hy hyU
      apply hy.2
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      rw [← hUC]
      exact subset_closure hyU
    have hdis' : Disjoint (interior (closure (packetFrameProduct hp hlarge))) U := by
      apply Set.disjoint_left.mpr
      intro y hy hyU
      exact Set.disjoint_left.mp (hdis.closure_left hU) (interior_subset hy) hyU
    apply Set.disjoint_left.mp (hdis'.closure_right isOpen_interior) hx
    rwa [hUC]
  · exact hframe.subset_interior_closure

/-- The same exact identity in the original physical Euclidean space.
Only topology is transported; no norm or measure identification is used. -/
theorem packetFrame_regularOpen {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) :
    interior (closure (packetFrame hp hlarge)) = packetFrame hp hlarge := by
  apply (coordHomeomorph p).injective.image_injective
  simpa only [(coordHomeomorph p).image_interior,(coordHomeomorph p).image_closure,
    packetFrame_split_image] using packetFrameProduct_regularOpen hp hlarge

end RitzPk.PacketPacking
