import RitzPk.Completion.HighDim.PacketDomain
import RitzPk.Geometry.PhysicalMeshJoin

/-!
# Whole closed children in product coordinates

The products below only describe the literal sets. They do not transport
the Euclidean energy or replace the actual child by its bounding box.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev
open scoped BigOperators Topology

variable {p M : ℕ} (hp : 0 < p) (hlarge : 100*100^p < M)

theorem root_split_image (p M : ℕ) :
    (coordHomeomorph p) '' physicalRoot p M = rootOpen p M := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨joinCoord p x,by simpa [physicalRoot] using hx,split_join p x⟩

theorem root_closure_split_image (p M : ℕ) :
    (coordHomeomorph p) '' closure (physicalRoot p M) = closure (rootOpen p M) := by
  rw [(coordHomeomorph p).image_closure,root_split_image]

def childProduct (i : Fin (childCount p M)) : Ambient p ≃ₜ Ambient p :=
  ((coordHomeomorph p).symm.trans (physicalChild hp hlarge i).homeomorph).trans
    (coordHomeomorph p)

theorem childProduct_apply (i : Fin (childCount p M)) (x : Ambient p) :
    childProduct hp hlarge i x = (childTangential p M i x.1,scale M*x.2) := by
  apply Prod.ext
  · exact (child_tangent hp hlarge i (joinCoord p x)).trans (by rw [split_join])
  · exact (child_normal hp hlarge i (joinCoord p x)).trans (by rw [split_join])

/-- The affine formula is used for complete segments, not just vertices. -/
theorem childProduct_mix (i : Fin (childCount p M)) (x y : Ambient p)
    (a b : ℝ) (hab : a+b=1) :
    childProduct hp hlarge i (a • x+b • y) =
      a • childProduct hp hlarge i x+b • childProduct hp hlarge i y := by
  rw [childProduct_apply,childProduct_apply,childProduct_apply]
  apply Prod.ext
  · funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · change center p M i+scale M*(a*x.1 (Fin.last p)+b*y.1 (Fin.last p)) =
        a*(center p M i+scale M*x.1 (Fin.last p))+
          b*(center p M i+scale M*y.1 (Fin.last p))
      nlinarith [congrArg (fun c : ℝ => c*center p M i) hab]
    · change scale M*(coordSign p l.succ.castSucc*(a*x.1 l.castSucc+b*y.1 l.castSucc)) =
        a*(scale M*(coordSign p l.succ.castSucc*x.1 l.castSucc))+
          b*(scale M*(coordSign p l.succ.castSucc*y.1 l.castSucc))
      ring
  · change scale M*(a*x.2+b*y.2) = a*(scale M*x.2)+b*(scale M*y.2)
    ring

def closedChildProduct (i : Fin (childCount p M)) : Set (Ambient p) :=
  childProduct hp hlarge i '' closure (rootOpen p M)

def closedChildBox (i : Fin (childCount p M)) : Set (Ambient p) :=
  projectedBox p M i 0 ×ˢ Icc (-2*scale M) (2*scale M)

theorem closedChildProduct_eq_image (i : Fin (childCount p M)) :
    closedChildProduct hp hlarge i = (coordHomeomorph p) ''
      ((physicalChild hp hlarge i).apply '' closure (physicalRoot p M)) := by
  rw [closedChildProduct,← root_closure_split_image p M]
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,by simp [childProduct,Homeomorph.trans_apply] <;> rfl⟩
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨(coordHomeomorph p) y,⟨y,hy,rfl⟩,by simp [childProduct,Homeomorph.trans_apply] <;> rfl⟩

theorem rootEnvelope_join_iff (x : Ambient p) :
    joinCoord p x ∈ rootEnvelope p M ↔ x ∈ outerClosedBox p M := by
  simp [rootEnvelope,joinCoord,outerClosedBox,rootBox,abs_le]

theorem childProduct_outer_subset_box (i : Fin (childCount p M)) :
    childProduct hp hlarge i '' outerClosedBox p M ⊆ closedChildBox (M := M) i := by
  rintro _ ⟨x,hx,rfl⟩
  have hy := (rootEnvelope_join_iff x).mpr hx
  refine ⟨?_,?_⟩
  · exact child_projected hp hlarge i hy
  · rw [childProduct_apply]
    change -2*scale M ≤ scale M*x.2 ∧ scale M*x.2 ≤ 2*scale M
    have h1 := mul_le_mul_of_nonneg_left hx.2.1 (scale_small_of_large hp hlarge).1.le
    have h2 := mul_le_mul_of_nonneg_left hx.2.2 (scale_small_of_large hp hlarge).1.le
    constructor <;> nlinarith

/-- Membership of the actual preimage in the bounding box is proved from
all coordinates of the real signed permutation. -/
theorem childProduct_preimage_box (i : Fin (childCount p M)) {x : Ambient p}
    (hx : childProduct hp hlarge i x ∈ closedChildBox (M := M) i) :
    x ∈ outerClosedBox p M := by
  have ht := (scale_small_of_large hp hlarge).1
  have hM : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [childProduct_apply] at hx
  refine ⟨?_,?_⟩
  · intro j
    refine Fin.lastCases ?_ (fun a => ?_) j
    · have h := hx.1 0
      change |center p M i+scale M*x.1 (Fin.last p)-center p M i| ≤ 4*scale M+0 at h
      rw [add_sub_cancel_left,abs_mul,abs_of_pos ht,add_zero] at h
      change |x.1 (Fin.last p)| ≤ parentWidth p M (Fin.last p)+0
      rw [parentWidth,halfWidth_last,add_zero]
      nlinarith
    · have h := hx.1 a.succ
      have hs : |coordSign p a.succ.castSucc|=1 := by
        unfold coordSign; split_ifs <;> norm_num
      have ha : a.succ ≠ (0 : Fin (p+1)) := Fin.succ_ne_zero a
      simp only [childTangential,Fin.cases_succ,projectedWidth,ha,if_false,
        sub_zero,add_zero,abs_mul,abs_of_pos ht,hs,one_mul] at h
      rw [← halfWidth_succ p (M : ℝ) hM a] at h
      change |x.1 a.castSucc| ≤ parentWidth p M a.castSucc+0
      rw [add_zero]
      exact le_of_mul_le_mul_left h ht
  · have h1 := hx.2.1
    have h2 := hx.2.2
    change -2 ≤ x.2 ∧ x.2 ≤ 2
    constructor <;> nlinarith

theorem childProduct_outer_image (i : Fin (childCount p M)) :
    childProduct hp hlarge i '' outerClosedBox p M = closedChildBox (M := M) i := by
  apply Subset.antisymm (childProduct_outer_subset_box hp hlarge i)
  intro x hx
  refine ⟨(childProduct hp hlarge i).symm x,?_,(childProduct hp hlarge i).apply_symm_apply x⟩
  apply childProduct_preimage_box hp hlarge i
  simpa using hx

theorem closedChildProduct_subset_box (i : Fin (childCount p M)) :
    closedChildProduct hp hlarge i ⊆ closedChildBox (M := M) i :=
  (image_mono (closure_rootOpen_subset_outerClosedBox p M)).trans
    (childProduct_outer_subset_box hp hlarge i)

/-- The complement of the actual closed child inside its closed bounding
box is exactly its open notch mouth. Interfaces are included correctly. -/
theorem child_box_sdiff_closedChild {i : Fin (childCount p M)} {x : Ambient p}
    (hx : x ∈ closedChildBox (M := M) i)
    (hout : x ∉ closedChildProduct hp hlarge i) :
    (childProduct hp hlarge i).symm x ∈ openMouth p := by
  have hbox : (childProduct hp hlarge i).symm x ∈ outerClosedBox p M := by
    apply childProduct_preimage_box hp hlarge i
    simpa using hx
  by_contra hm
  apply hout
  exact ⟨(childProduct hp hlarge i).symm x,
    closedBox_outside_openMouth_mem_closure hp hlarge hbox hm,
    (childProduct hp hlarge i).apply_symm_apply x⟩

def packetFrameProduct : Set (Ambient p) :=
  rootOpen p M \ ⋃ i, closedChildProduct hp hlarge i

def packetFrame : Set (E (p+2)) :=
  physicalRoot p M \ ⋃ i, (physicalChild hp hlarge i).apply '' closure (physicalRoot p M)

theorem packetFrame_split_image :
    (coordHomeomorph p) '' packetFrame hp hlarge = packetFrameProduct hp hlarge := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨hy.1,?_⟩
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rw [closedChildProduct_eq_image] at hi
    obtain ⟨z,hz,he⟩ := hi
    have hzy : z=y := (coordHomeomorph p).injective he
    exact hy.2 (mem_iUnion.mpr ⟨i,hzy ▸ hz⟩)
  · intro hx
    refine ⟨joinCoord p x,⟨?_,?_⟩,split_join p x⟩
    · simpa [physicalRoot] using hx.1
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      apply hx.2
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      rw [closedChildProduct_eq_image]
      exact ⟨joinCoord p x,hi,split_join p x⟩

theorem packetFrame_isOpen : IsOpen (packetFrame hp hlarge) := by
  apply (physicalRoot_isOpen p M).sdiff
  apply isClosed_iUnion_of_finite
  intro i
  exact (physicalChild hp hlarge i).homeomorph.isClosedMap _ isClosed_closure

end RitzPk.PacketPacking
