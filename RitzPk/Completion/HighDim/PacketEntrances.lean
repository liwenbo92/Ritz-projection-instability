import RitzPk.Completion.HighDim.BoxPyramids
import RitzPk.Completion.HighDim.PacketPlacement

/-!
# Whole root and child entrance pyramids in the literal packet frame

The source's bases are used as full closed boxes, including mouth edges.
Root entrances point to negative normal height. Child entrances point
through the actual open notch mouth to local last coordinate five.
All normal heights are fixed before compression. These constructions
do not assert that the three connecting networks have been completed.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open RitzPk.Completion.HighDim.PacketParameters (portCenter)
open Set MeasureTheory RitzMain.Analysis.Sobolev
open RitzPk.Completion.HighDim
open scoped Topology

variable {n M : ℕ} (hn : 0 < n) (hlarge : 100*100^n < M)

def routingSlabWidth (M : ℕ) : ℝ := scale M/8
def routingDepth (M : ℕ) : ℝ := (scale M)^2/256

def portLower (n : ℕ) (a : Fin 2) (j : Fin (n+1)) : ℝ :=
  if j=0 then portCenter a-1/8 else if j=Fin.last n then 3 else -1/8

def portUpper (n : ℕ) (a : Fin 2) (j : Fin (n+1)) : ℝ :=
  if j=0 then portCenter a+1/8 else if j=Fin.last n then 4 else 1/8

def entranceTip (n : ℕ) (a : Fin 2) (last : ℝ) (j : Fin (n+1)) : ℝ :=
  if j=0 then portCenter a else if j=Fin.last n then last else 0

def routingPortBase (n : ℕ) (a : Fin 2) : Set (Ambient n) :=
  {x | x.2=0 ∧ ∀ j, portLower n a j ≤ x.1 j ∧ x.1 j ≤ portUpper n a j}

def rootEntrance (n M : ℕ) (a : Fin 2) : Set (Ambient n) :=
  boxPyramid (portLower n a) (portUpper n a) (entranceTip n a (3/2)) (-routingDepth M)

def rootEntranceInterior (n M : ℕ) (a : Fin 2) : Set (Ambient n) :=
  boxPyramidInterior (portLower n a) (portUpper n a) (entranceTip n a (3/2)) (-routingDepth M)

def childEntranceLocal (n M : ℕ) (a : Fin 2) : Set (Ambient n) :=
  boxPyramid (portLower n a) (portUpper n a) (entranceTip n a 5) (routingDepth M/scale M)

def childEntranceLocalInterior (n M : ℕ) (a : Fin 2) : Set (Ambient n) :=
  boxPyramidInterior (portLower n a) (portUpper n a) (entranceTip n a 5)
    (routingDepth M/scale M)

def childEntrance (i : Fin (childCount n M)) (a : Fin 2) : Set (Ambient n) :=
  childProduct hn hlarge i '' childEntranceLocal n M a

def childEntranceInterior (i : Fin (childCount n M)) (a : Fin 2) : Set (Ambient n) :=
  childProduct hn hlarge i '' childEntranceLocalInterior n M a

include hn hlarge in
theorem routingSlabWidth_bounds : 0 < routingSlabWidth M ∧ routingSlabWidth M < scale M/4 := by
  have ht := (scale_small_of_large hn hlarge).1
  dsimp [routingSlabWidth]
  constructor <;> linarith

include hn hlarge in
theorem routingDepth_bounds : 0 < routingDepth M ∧
    routingDepth M < scale M*routingSlabWidth M/16 ∧ routingDepth M < scale M/16 := by
  have ht := scale_small_of_large hn hlarge
  have hsq : 0 < (scale M)^2 := sq_pos_of_pos ht.1
  have hsmall : (scale M)^2 < scale M := by nlinarith [ht.2.1]
  dsimp [routingDepth,routingSlabWidth]
  constructor
  · positivity
  · constructor <;> nlinarith

include hn hlarge in
theorem localEntranceHeight_bounds : 0 < routingDepth M/scale M ∧
    routingDepth M/scale M < 1 := by
  have ht := (scale_small_of_large hn hlarge).1
  have hd := routingDepth_bounds hn hlarge
  exact ⟨div_pos hd.1 ht,(div_lt_one ht).mpr (by linarith [hd.2.2])⟩

theorem portLower_lt_upper (n : ℕ) (a : Fin 2) (j : Fin (n+1)) :
    portLower n a j < portUpper n a j := by
  unfold portLower portUpper
  split_ifs <;> norm_num <;> linarith

theorem portCenter_abs (a : Fin 2) : |portCenter a|=1 := by
  unfold portCenter
  split_ifs <;> norm_num

include hn in
theorem last_ne_first : (Fin.last n : Fin (n+1)) ≠ 0 := by
  intro he
  have hv : n=0 := by simpa using congrArg Fin.val he
  exact (ne_of_gt hn) hv

include hn in
theorem routingPortBase_notch (a : Fin 2) {x : Ambient n}
    (hx : x ∈ routingPortBase n a) : x.1 ∈ notchFootprint n := by
  refine ⟨?_,?_⟩
  · intro j
    have hj : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
    have h := hx.2 j.castSucc
    by_cases hj0 : j.castSucc=0
    · simp only [portLower,portUpper,if_pos hj0] at h
      have hab : |x.1 j.castSucc-portCenter a| ≤ 1/8 := abs_le.mpr ⟨by linarith,by linarith⟩
      have hb : |x.1 j.castSucc| ≤ |x.1 j.castSucc-portCenter a|+|portCenter a| := by
        simpa only [sub_add_cancel] using abs_add_le (x.1 j.castSucc-portCenter a) (portCenter a)
      rw [portCenter_abs] at hb
      linarith
    · simp only [portLower,portUpper,hj0,hj,if_false] at h
      exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  · have hl := hx.2 (Fin.last n)
    simp only [portLower,portUpper,last_ne_first hn,if_false,if_true] at hl
    exact ⟨by linarith [hl.1],hl.2⟩

include hn hlarge in
theorem routingPortBase_width (a : Fin 2) {x : Ambient n}
    (hx : x ∈ routingPortBase n a) (j : Fin (n+1)) :
    |x.1 j| ≤ parentWidth n M j := by
  have hw := halfWidth_ge_four n (M : ℝ) (scale_small_of_large hn hlarge).2.2 j
  change 4 ≤ parentWidth n M j at hw
  have h := hx.2 j
  by_cases hj0 : j=0
  · simp only [portLower,portUpper,if_pos hj0] at h
    have hab : |x.1 j-portCenter a| ≤ 1/8 := abs_le.mpr ⟨by linarith,by linarith⟩
    have hb : |x.1 j| ≤ |x.1 j-portCenter a|+|portCenter a| := by
      simpa only [sub_add_cancel] using abs_add_le (x.1 j-portCenter a) (portCenter a)
    rw [portCenter_abs] at hb
    change 4 ≤ parentWidth n M j at hw
    linarith
  · by_cases hjl : j=Fin.last n
    · simp only [portLower,portUpper,if_neg hj0,if_pos hjl] at h
      exact (abs_le.mpr ⟨by linarith,h.2⟩).trans hw
    · simp only [portLower,portUpper,hj0,hjl,if_false] at h
      exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

include hn hlarge in
theorem routingPortBase_frontier (a : Fin 2) :
    routingPortBase n a ⊆ frontier (rootOpen n M) := by
  intro x hx
  obtain ⟨z,s⟩ := x
  have hs : s=0 := hx.1
  subst s
  exact floor_mem_root_frontier hn hlarge (routingPortBase_width hn hlarge a hx)
    (routingPortBase_notch hn a hx)

theorem rootEntrance_base (a : Fin 2) {x : Ambient n} (hs : x.2=0) :
    x ∈ rootEntrance n M a ↔ x ∈ routingPortBase n a := by
  obtain ⟨z,s⟩ := x
  change s=0 at hs
  subst s
  simpa only [rootEntrance,routingPortBase,mem_setOf_eq,true_and] using
    boxPyramid_base (portLower n a) (portUpper n a) (entranceTip n a (3/2)) (-routingDepth M) z

theorem childEntranceLocal_base (a : Fin 2) {x : Ambient n} (hs : x.2=0) :
    x ∈ childEntranceLocal n M a ↔ x ∈ routingPortBase n a := by
  obtain ⟨z,s⟩ := x
  change s=0 at hs
  subst s
  simpa only [childEntranceLocal,routingPortBase,mem_setOf_eq,true_and] using
    boxPyramid_base (portLower n a) (portUpper n a) (entranceTip n a 5)
      (routingDepth M/scale M) z

include hn in
/-- Both complete root entrances stay above projected last coordinate
3/2, which separates them from every child projection. -/
theorem rootEntrance_last (a : Fin 2) {x : Ambient n} (hx : x ∈ rootEntrance n M a) :
    (3/2 : ℝ) ≤ x.1 (Fin.last n) ∧ x.1 (Fin.last n) ≤ 4 := by
  have h := boxPyramid_coordinate_bounds _ _ _ _ hx (Fin.last n)
  simp only [portLower,portUpper,entranceTip,last_ne_first hn,if_false,if_true] at h
  rw [min_eq_right (by norm_num : (3/2:ℝ) ≤ 3),max_eq_left (by norm_num : (3/2:ℝ) ≤ 4)] at h
  exact h

include hn hlarge in
theorem rootEntrance_normal (a : Fin 2) {x : Ambient n} (hx : x ∈ rootEntrance n M a) :
    -routingDepth M ≤ x.2 ∧ x.2 ≤ 0 := by
  have hd := (routingDepth_bounds hn hlarge).1
  have hr := hx.1
  have hr' := hx.2.1
  change 0 ≤ x.2/(-routingDepth M) at hr
  change x.2/(-routingDepth M) ≤ 1 at hr'
  have he : x.2=(-routingDepth M)*(x.2/(-routingDepth M)) := by
    field_simp [ne_of_gt hd]
  have hlo := mul_nonneg hd.le hr
  have hhi := mul_le_mul_of_nonneg_left hr' hd.le
  constructor <;> nlinarith

include hn hlarge in
/-- Apart from the complete base, the entire closed pyramid lies in
the actual open root. In particular its mouth edge at last coordinate
four is reached only at the true base. -/
theorem rootEntrance_off_base_in_root (a : Fin 2) {x : Ambient n}
    (hx : x ∈ rootEntrance n M a) (hs : x.2 ≠ 0) : x ∈ rootOpen n M := by
  have hd := routingDepth_bounds hn hlarge
  have ht := scale_small_of_large hn hlarge
  have hsn := rootEntrance_normal hn hlarge a hx
  have hneg : x.2 < 0 := lt_of_le_of_ne hsn.2 hs
  have hr : 0 < pyramidLevel (-routingDepth M) x :=
    div_pos_of_neg_of_neg hneg (by linarith [hd.1])
  refine ⟨?_,⟨by linarith [hd.2.2,ht.2.1],by linarith⟩,?_⟩
  · intro j
    have hw := halfWidth_ge_four n (M : ℝ) ht.2.2 j
    have hb := boxPyramid_coordinate_bounds _ _ _ _ hx j
    by_cases hj0 : j=0
    · simp only [portLower,portUpper,entranceTip,if_pos hj0] at hb
      have hlo : portCenter a-1/8 ≤ portCenter a := by linarith
      have hhi : portCenter a ≤ portCenter a+1/8 := by linarith
      rw [min_eq_left hlo,max_eq_left hhi] at hb
      have hab : |x.1 j-portCenter a| ≤ 1/8 := abs_le.mpr ⟨by linarith,by linarith⟩
      have hab' := abs_add_le (x.1 j-portCenter a) (portCenter a)
      rw [sub_add_cancel,portCenter_abs] at hab'
      change 4 ≤ parentWidth n M j at hw
      linarith
    · by_cases hjl : j=Fin.last n
      · have h := (hx.2.2 j).2
        simp only [portUpper,entranceTip,hjl,last_ne_first hn,if_false,if_true] at h
        have hlo := (rootEntrance_last hn a hx).1
        rw [hjl,parentWidth,halfWidth_last]
        rw [abs_of_nonneg (by linarith : 0 ≤ x.1 (Fin.last n))]
        nlinarith
      · simp only [portLower,portUpper,entranceTip,hj0,hjl,if_false,
        min_eq_left (by norm_num : -(1/8:ℝ) ≤ 0), max_eq_left (by norm_num : (0:ℝ) ≤ 1/8), neg_div] at hb
        have hab : |x.1 j| ≤ 1/8 := abs_le.mpr hb
        change 4 ≤ parentWidth n M j at hw
        linarith
  · intro hnotch
    linarith [hnotch.2.1]

theorem rootEntrance_avoids_children (a : Fin 2) {x : Ambient n}
    (hx : x ∈ rootEntrance n M a) : x ∉ ⋃ i, closedChildProduct hn hlarge i := by
  intro hc
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  have hb := (closedChildProduct_subset_box hn hlarge i hi).1
  have ht := scale_small_of_large hn hlarge
  have he : x.1 ∈ projectedBox n M i (2*scale M) := by
    intro j
    exact (hb j).trans (by linarith [ht.1])
  have hl := expanded_last_small hn (show 0<M by omega) ht.2.1 i he
  have hr := (rootEntrance_last hn a hx).1
  have hab := le_abs_self (x.1 (Fin.last n))
  linarith

theorem rootEntrance_off_base_in_frame (a : Fin 2) {x : Ambient n}
    (hx : x ∈ rootEntrance n M a) (hs : x.2 ≠ 0) : x ∈ packetFrameProduct hn hlarge :=
  ⟨rootEntrance_off_base_in_root hn hlarge a hx hs,rootEntrance_avoids_children hn hlarge a hx⟩

include hn hlarge in
/-- Exact whole-base contact; no contact is added on an outer face or
on the side wall of the root notch. -/
theorem rootEntrance_root_contact (a : Fin 2) :
    rootEntrance n M a ∩ frontier (rootOpen n M)=routingPortBase n a := by
  ext x
  constructor
  · rintro ⟨hx,hf⟩
    have hs : x.2=0 := by
      by_contra hs
      have hi := rootEntrance_off_base_in_root hn hlarge a hx hs
      rw [frontier,(rootOpen_isOpen n M).interior_eq] at hf
      exact hf.2 hi
    exact (rootEntrance_base a hs).mp hx
  · intro hx
    exact ⟨(rootEntrance_base a hx.1).mpr hx,routingPortBase_frontier hn hlarge a hx⟩

include hn hlarge in
theorem closure_rootEntranceInterior (a : Fin 2) :
    closure (rootEntranceInterior n M a)=rootEntrance n M a :=
  closure_boxPyramidInterior _ _ _ (neg_ne_zero.mpr (ne_of_gt (routingDepth_bounds hn hlarge).1))
    (portLower_lt_upper n a)

theorem rootEntranceInterior_in_frame (a : Fin 2) :
    rootEntranceInterior n M a ⊆ packetFrameProduct hn hlarge := by
  intro x hx
  apply rootEntrance_off_base_in_frame hn hlarge a (boxPyramidInterior_subset _ _ _ _ hx)
  intro hs
  have hr := hx.1
  simp only [pyramidLevel,hs,zero_div] at hr
  exact lt_irrefl 0 hr

include hn hlarge in
/-- Every nonbase point of a complete child entrance is in the open
mouth, including the interface at local last coordinate four. -/
theorem childEntranceLocal_off_base_in_mouth (a : Fin 2) {x : Ambient n}
    (hx : x ∈ childEntranceLocal n M a) (hs : x.2 ≠ 0) : x ∈ openMouth n := by
  have hh := localEntranceHeight_bounds hn hlarge
  have he : x.2=(routingDepth M/scale M)*pyramidLevel (routingDepth M/scale M) x := by
    unfold pyramidLevel
    exact (mul_div_cancel₀ _ (ne_of_gt hh.1)).symm
  have hr := hx.1
  have hr' := hx.2.1
  have hs0 : 0 < x.2 := by
    have hsn : 0 ≤ x.2 := by rw [he]; exact mul_nonneg hh.1.le hr
    exact lt_of_le_of_ne hsn (Ne.symm hs)
  refine ⟨hs0,?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hr' hh.1.le]
  · intro j
    have hjl : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
    have hb := boxPyramid_coordinate_bounds _ _ _ _ hx j.castSucc
    by_cases hj0 : j.castSucc=0
    · simp only [portLower,portUpper,entranceTip,if_pos hj0] at hb
      rw [min_eq_left (by linarith : portCenter a-1/8 ≤ portCenter a),
        max_eq_left (by linarith : portCenter a ≤ portCenter a+1/8)] at hb
      have hab : |x.1 j.castSucc-portCenter a| ≤ 1/8 := abs_le.mpr ⟨by linarith,by linarith⟩
      have hab' := abs_add_le (x.1 j.castSucc-portCenter a) (portCenter a)
      rw [sub_add_cancel,portCenter_abs] at hab'
      linarith
    · simp only [portLower,portUpper,entranceTip,hj0,hjl,if_false,
        min_eq_left (by norm_num : -(1/8:ℝ) ≤ 0), max_eq_left (by norm_num : (0:ℝ) ≤ 1/8), neg_div] at hb
      exact (abs_le.mpr hb).trans_lt (by norm_num)
  · have hb := boxPyramid_coordinate_bounds _ _ _ _ hx (Fin.last n)
    have hlast : 3 ≤ x.1 (Fin.last n) ∧ x.1 (Fin.last n) ≤ 5 := by
      simp only [portLower,portUpper,entranceTip,last_ne_first hn,if_false,if_true] at hb
      rw [min_eq_left (by norm_num : (3:ℝ) ≤ 5),max_eq_right (by norm_num : (4:ℝ) ≤ 5)] at hb
      exact hb
    linarith

include hn in
theorem childEntranceLocal_bounds (a : Fin 2) {x : Ambient n}
    (hx : x ∈ childEntranceLocal n M a) :
    |x.1 (Fin.last n)| ≤ 5 ∧ ∀ j : Fin n, |x.1 j.castSucc| ≤ 9/8 := by
  constructor
  · have hb := boxPyramid_coordinate_bounds _ _ _ _ hx (Fin.last n)
    have hlast : 3 ≤ x.1 (Fin.last n) ∧ x.1 (Fin.last n) ≤ 5 := by
      simp only [portLower,portUpper,entranceTip,last_ne_first hn,if_false,if_true] at hb
      rw [min_eq_left (by norm_num : (3:ℝ) ≤ 5),max_eq_right (by norm_num : (4:ℝ) ≤ 5)] at hb
      exact hb
    exact abs_le.mpr ⟨by linarith,hlast.2⟩
  · intro j
    have hjl : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
    have hb := boxPyramid_coordinate_bounds _ _ _ _ hx j.castSucc
    by_cases hj0 : j.castSucc=0
    · simp only [portLower,portUpper,entranceTip,if_pos hj0] at hb
      rw [min_eq_left (by linarith : portCenter a-1/8 ≤ portCenter a),
        max_eq_left (by linarith : portCenter a ≤ portCenter a+1/8)] at hb
      have hab : |x.1 j.castSucc-portCenter a| ≤ 1/8 := abs_le.mpr ⟨by linarith,by linarith⟩
      have hab' := abs_add_le (x.1 j.castSucc-portCenter a) (portCenter a)
      rw [sub_add_cancel,portCenter_abs] at hab'
      linarith
    · simp only [portLower,portUpper,entranceTip,hj0,hjl,if_false,
        min_eq_left (by norm_num : -(1/8:ℝ) ≤ 0), max_eq_left (by norm_num : (0:ℝ) ≤ 1/8), neg_div] at hb
      exact (abs_le.mpr hb).trans (by norm_num)

theorem childEntrance_projected (i : Fin (childCount n M)) (a : Fin 2)
    {x : Ambient n} (hx : x ∈ childEntrance hn hlarge i a) :
    x.1 ∈ projectedBox n M i (2*scale M) := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [childProduct_apply]
  have hb := childEntranceLocal_bounds hn a hy
  have ht := scale_small_of_large hn hlarge
  have hMR : 0 < (M : ℝ) := by exact_mod_cast (show 0<M by omega)
  intro j
  refine Fin.cases ?_ (fun l => ?_) j
  · change |center n M i+scale M*y.1 (Fin.last n)-center n M i| ≤
      4*scale M+2*scale M
    rw [add_sub_cancel_left,abs_mul,abs_of_pos ht.1]
    nlinarith [mul_le_mul_of_nonneg_left hb.1 ht.1.le]
  · have hj : l.succ ≠ (0 : Fin (n+1)) := Fin.succ_ne_zero l
    have hs : |coordSign n l.succ.castSucc|=1 := by
      unfold coordSign; split_ifs <;> norm_num
    change |scale M*(coordSign n l.succ.castSucc*y.1 l.castSucc)-0| ≤
      projectedWidth n M l.succ+2*scale M
    rw [sub_zero,abs_mul,abs_of_pos ht.1,abs_mul,hs,one_mul,
      projectedWidth,if_neg hj,← halfWidth_succ n (M : ℝ) hMR l]
    have hw := halfWidth_ge_four n (M : ℝ) ht.2.2 l.castSucc
    have hyw : |y.1 l.castSucc| ≤ halfWidth n M l.castSucc := by linarith [hb.2 l]
    unfold scale at *
    exact (mul_le_mul_of_nonneg_left hyw ht.1.le).trans (by linarith [ht.1])

theorem childEntrance_normal (i : Fin (childCount n M)) (a : Fin 2)
    {x : Ambient n} (hx : x ∈ childEntrance hn hlarge i a) :
    0 ≤ x.2 ∧ x.2 ≤ routingDepth M := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [childProduct_apply]
  have ht := (scale_small_of_large hn hlarge).1
  have hh := localEntranceHeight_bounds hn hlarge
  have he : y.2=(routingDepth M/scale M)*pyramidLevel (routingDepth M/scale M) y := by
    unfold pyramidLevel
    exact (mul_div_cancel₀ _ (ne_of_gt hh.1)).symm
  have hy0 : 0 ≤ y.2 := by rw [he]; exact mul_nonneg hh.1.le hy.1
  have hy1 : y.2 ≤ routingDepth M/scale M := (div_le_one hh.1).mp hy.2.1
  refine ⟨mul_nonneg ht.le hy0,?_⟩
  have hb := mul_le_mul_of_nonneg_left hy1 ht.le
  calc
    _ ≤ scale M*(routingDepth M/scale M) := hb
    _ = routingDepth M := by field_simp [ht.ne']

/-- The complete child pyramid, including its base, is strictly inside
the actual parent. The notch is excluded using the expanded last bound. -/
theorem childEntrance_in_root (i : Fin (childCount n M)) (a : Fin 2) :
    childEntrance hn hlarge i a ⊆ rootOpen n M := by
  intro x hx
  have hz := childEntrance_projected hn hlarge i a hx
  have hs := childEntrance_normal hn hlarge i a hx
  have hd := routingDepth_bounds hn hlarge
  have ht := scale_small_of_large hn hlarge
  refine ⟨expanded_inside_parent hn hlarge i hz,⟨by linarith,by linarith [hd.2.2,ht.2.1]⟩,?_⟩
  intro hnotch
  have hl := expanded_avoids_notch hn hlarge i hz
  linarith [hnotch.1.2.1]

theorem childEntrance_avoids_other (i j : Fin (childCount n M)) (hij : i ≠ j)
    (a : Fin 2) : Disjoint (childEntrance hn hlarge i a) (closedChildProduct hn hlarge j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hi := childEntrance_projected hn hlarge i a hx
  have hj := (closedChildProduct_subset_box hn hlarge j hy).1
  have ht := (scale_small_of_large hn hlarge).1
  have hj' : x.1 ∈ projectedBox n M j (2*scale M) := by
    intro l
    exact (hj l).trans (by linarith)
  exact Set.disjoint_left.mp (expanded_disjoint (show 0<M by omega) hij) hi hj'

theorem childEntrance_off_base_in_frame (i : Fin (childCount n M)) (a : Fin 2)
    {x : Ambient n} (hx : x ∈ childEntrance hn hlarge i a) (hs : x.2 ≠ 0) :
    x ∈ packetFrameProduct hn hlarge := by
  refine ⟨childEntrance_in_root hn hlarge i a hx,?_⟩
  intro hc
  obtain ⟨j,hj⟩ := mem_iUnion.mp hc
  by_cases hij : i=j
  · subst j
    obtain ⟨y,hy,rfl⟩ := hx
    have hys : y.2 ≠ 0 := by
      intro hy0
      apply hs
      simp only [childProduct_apply,hy0,mul_zero]
    have hm := childEntranceLocal_off_base_in_mouth hn hlarge a hy hys
    obtain ⟨z,hz,he⟩ := hj
    have hzy : z=y := (childProduct hn hlarge i).injective he
    exact Set.disjoint_left.mp (closure_rootOpen_disjoint_openMouth n M) (hzy ▸ hz) hm
  · exact Set.disjoint_left.mp (childEntrance_avoids_other hn hlarge i j hij a) hx hj

theorem closure_childEntranceInterior (i : Fin (childCount n M)) (a : Fin 2) :
    closure (childEntranceInterior hn hlarge i a)=childEntrance hn hlarge i a := by
  rw [childEntranceInterior,← (childProduct hn hlarge i).image_closure]
  rw [show closure (childEntranceLocalInterior n M a)=childEntranceLocal n M a from
    closure_boxPyramidInterior _ _ _ (ne_of_gt (localEntranceHeight_bounds hn hlarge).1)
      (portLower_lt_upper n a)]
  rfl

theorem childEntranceInterior_in_frame (i : Fin (childCount n M)) (a : Fin 2) :
    childEntranceInterior hn hlarge i a ⊆ packetFrameProduct hn hlarge := by
  rintro _ ⟨x,hx,rfl⟩
  apply childEntrance_off_base_in_frame hn hlarge i a
    ⟨x,boxPyramidInterior_subset _ _ _ _ hx,rfl⟩
  intro hs
  have ht := (scale_small_of_large hn hlarge).1
  have hs0 : x.2=0 := by
    rw [childProduct_apply] at hs
    exact (mul_eq_zero.mp hs).resolve_left (ne_of_gt ht)
  have hr := hx.1
  simp only [pyramidLevel,hs0,zero_div] at hr
  exact lt_irrefl 0 hr

/-- Whole-base contact with the actual child frontier. The open-mouth
points at positive local normal height are excluded from that frontier. -/
theorem childEntrance_child_contact (i : Fin (childCount n M)) (a : Fin 2) :
    childEntrance hn hlarge i a ∩
      (childProduct hn hlarge i '' frontier (rootOpen n M)) =
      childProduct hn hlarge i '' routingPortBase n a := by
  ext x
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,⟨z,hz,he⟩⟩
    have hzy : z=y := (childProduct hn hlarge i).injective he
    subst z
    have hs : y.2=0 := by
      by_contra hs
      have hm := childEntranceLocal_off_base_in_mouth hn hlarge a hy hs
      exact Set.disjoint_left.mp (closure_rootOpen_disjoint_openMouth n M)
        (frontier_subset_closure hz) hm
    exact ⟨y,(childEntranceLocal_base a hs).mp hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,(childEntranceLocal_base a hy.1).mpr hy,rfl⟩,
      ⟨y,routingPortBase_frontier hn hlarge a hy,rfl⟩⟩

theorem childEntrance_no_root_contact (i : Fin (childCount n M)) (a : Fin 2) :
    childEntrance hn hlarge i a ∩ frontier (rootOpen n M)=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,hf⟩
  rw [frontier,(rootOpen_isOpen n M).interior_eq] at hf
  exact hf.2 (childEntrance_in_root hn hlarge i a hx)

theorem childEntrance_no_other_contact (i j : Fin (childCount n M)) (hij : i ≠ j)
    (a : Fin 2) : childEntrance hn hlarge i a ∩
      (childProduct hn hlarge j '' frontier (rootOpen n M))=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,⟨y,hy,rfl⟩⟩
  exact Set.disjoint_left.mp (childEntrance_avoids_other hn hlarge i j hij a) hx
    ⟨y,frontier_subset_closure hy,rfl⟩

theorem rootEntrance_no_child_contact (a : Fin 2) (i : Fin (childCount n M)) :
    rootEntrance n M a ∩ (childProduct hn hlarge i '' frontier (rootOpen n M))=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,⟨y,hy,rfl⟩⟩
  exact rootEntrance_avoids_children hn hlarge a hx
    (mem_iUnion.mpr ⟨i,⟨y,frontier_subset_closure hy,rfl⟩⟩)

theorem portPyramid_first (a : Fin 2) (last h : ℝ) {x : Ambient n}
    (hx : x ∈ boxPyramid (portLower n a) (portUpper n a) (entranceTip n a last) h) :
    portCenter a-1/8 ≤ x.1 0 ∧ x.1 0 ≤ portCenter a+1/8 := by
  have hb := boxPyramid_coordinate_bounds _ _ _ _ hx 0
  simp only [portLower,portUpper,entranceTip,if_true] at hb
  rw [min_eq_left (by linarith : portCenter a-1/8 ≤ portCenter a),
    max_eq_left (by linarith : portCenter a ≤ portCenter a+1/8)] at hb
  exact hb

theorem port_intervals_disjoint : Pairwise (fun a b : Fin 2 =>
    Disjoint (Icc (portCenter a-1/8) (portCenter a+1/8))
      (Icc (portCenter b-1/8) (portCenter b+1/8))) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  intro z hz hw
  fin_cases a <;> fin_cases b <;> norm_num [portCenter] at * <;> linarith

/-- The full closed projected root entrances are separated, not just
their tips or their relative interiors. -/
theorem rootEntrance_projected_disjoint : Pairwise (fun a b : Fin 2 =>
    Disjoint (Prod.fst '' rootEntrance n M a) (Prod.fst '' rootEntrance n M b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have he : x.1 0=y.1 0 := congrFun (hxz.trans hyz.symm) 0
  have h1 := portPyramid_first a (3/2) (-routingDepth M) hx
  have h2 := portPyramid_first b (3/2) (-routingDepth M) hy
  rw [he] at h1
  exact Set.disjoint_left.mp (port_intervals_disjoint hab) h1 h2

def routingSecond : Fin (n+1) := (⟨0,hn⟩ : Fin n).succ

theorem childProduct_second (i : Fin (childCount n M)) (x : Ambient n) :
    (childProduct hn hlarge i x).1 (routingSecond hn) = -scale M*x.1 0 := by
  simp only [childProduct_apply,routingSecond,childTangential,Fin.cases_succ]
  have hs : coordSign n ((⟨0,hn⟩ : Fin n).succ.castSucc) = -1 := by
    simp [coordSign,hn]
  rw [hs]
  change scale M*(-1*x.1 0)=-scale M*x.1 0
  ring

theorem childEntrance_same_projected_disjoint (i : Fin (childCount n M)) :
    Pairwise (fun a b : Fin 2 => Disjoint (Prod.fst '' childEntrance hn hlarge i a)
      (Prod.fst '' childEntrance hn hlarge i b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro z ⟨_,⟨x,hx,rfl⟩,hxz⟩ ⟨_,⟨y,hy,rfl⟩,hyz⟩
  have he := congrFun (hxz.trans hyz.symm) (routingSecond hn)
  rw [childProduct_second,childProduct_second] at he
  have ht := (scale_small_of_large hn hlarge).1
  have hxy : x.1 0=y.1 0 := by nlinarith
  have h1 := portPyramid_first a 5 (routingDepth M/scale M) hx
  have h2 := portPyramid_first b 5 (routingDepth M/scale M) hy
  rw [hxy] at h1
  exact Set.disjoint_left.mp (port_intervals_disjoint hab) h1 h2

theorem childEntrance_distinct_projected_disjoint (i j : Fin (childCount n M))
    (hij : i ≠ j) (a b : Fin 2) :
    Disjoint (Prod.fst '' childEntrance hn hlarge i a) (Prod.fst '' childEntrance hn hlarge j b) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have h1 := childEntrance_projected hn hlarge i a hx
  have h2 := childEntrance_projected hn hlarge j b hy
  rw [hxz] at h1
  rw [hyz] at h2
  exact Set.disjoint_left.mp (expanded_disjoint (show 0<M by omega) hij) h1 h2

theorem root_child_entrances_projected_disjoint (a b : Fin 2) (i : Fin (childCount n M)) :
    Disjoint (Prod.fst '' rootEntrance n M a) (Prod.fst '' childEntrance hn hlarge i b) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have h1 := (rootEntrance_last hn a hx).1
  have h2 := expanded_last_small hn (show 0<M by omega)
    (scale_small_of_large hn hlarge).2.1 i (childEntrance_projected hn hlarge i b hy)
  rw [hxz] at h1
  rw [hyz] at h2
  linarith [le_abs_self (z (Fin.last n))]

include hn hlarge in
theorem rootEntrance_thin (a : Fin 2) {x : Ambient n} (hx : x ∈ rootEntrance n M a) :
    |x.2| < scale M*routingSlabWidth M/4 := by
  have hs := rootEntrance_normal hn hlarge a hx
  have hd := routingDepth_bounds hn hlarge
  have ht := (scale_small_of_large hn hlarge).1
  have hw := (routingSlabWidth_bounds hn hlarge).1
  have hab : |x.2| ≤ routingDepth M := abs_le.mpr ⟨hs.1,by linarith [hs.2]⟩
  nlinarith [mul_pos ht hw]

theorem childEntrance_thin (i : Fin (childCount n M)) (a : Fin 2) {x : Ambient n}
    (hx : x ∈ childEntrance hn hlarge i a) : |x.2| < scale M*routingSlabWidth M/4 := by
  have hs := childEntrance_normal hn hlarge i a hx
  have hd := routingDepth_bounds hn hlarge
  have ht := (scale_small_of_large hn hlarge).1
  have hw := (routingSlabWidth_bounds hn hlarge).1
  rw [abs_of_nonneg hs.1]
  nlinarith [mul_pos ht hw]

include hn hlarge in
theorem rootEntrance_compact (a : Fin 2) : IsCompact (rootEntrance n M a) :=
  boxPyramid_compact _ _ _ (neg_ne_zero.mpr (ne_of_gt (routingDepth_bounds hn hlarge).1))

theorem childEntrance_compact (i : Fin (childCount n M)) (a : Fin 2) :
    IsCompact (childEntrance hn hlarge i a) :=
  (boxPyramid_compact _ _ _ (ne_of_gt (localEntranceHeight_bounds hn hlarge).1)).image
    (childProduct hn hlarge i).continuous

theorem rootEntranceInterior_open (a : Fin 2) : IsOpen (rootEntranceInterior n M a) :=
  boxPyramidInterior_open _ _ _ _

theorem childEntranceInterior_open (i : Fin (childCount n M)) (a : Fin 2) :
    IsOpen (childEntranceInterior hn hlarge i a) :=
  (childProduct hn hlarge i).isOpenMap _ (boxPyramidInterior_open _ _ _ _)

include hn hlarge in
theorem rootEntranceInterior_connected (a : Fin 2) : IsConnected (rootEntranceInterior n M a) :=
  boxPyramidInterior_connected _ _ _
    (neg_ne_zero.mpr (ne_of_gt (routingDepth_bounds hn hlarge).1)) (portLower_lt_upper n a)

theorem childEntranceInterior_connected (i : Fin (childCount n M)) (a : Fin 2) :
    IsConnected (childEntranceInterior hn hlarge i a) :=
  (boxPyramidInterior_connected _ _ _ (ne_of_gt (localEntranceHeight_bounds hn hlarge).1)
    (portLower_lt_upper n a)).image _ (childProduct hn hlarge i).continuous.continuousOn

include hn hlarge in
theorem rootEntranceInterior_positive (a : Fin 2) :
    0 < volume ((coordHomeomorph n).symm '' rootEntranceInterior n M a) := by
  have ho := (coordHomeomorph n).symm.isOpenMap _ (rootEntranceInterior_open (n := n) (M := M) a)
  exact ho.measure_pos volume ((rootEntranceInterior_connected hn hlarge a).1.image _)

theorem childEntranceInterior_positive (i : Fin (childCount n M)) (a : Fin 2) :
    0 < volume ((coordHomeomorph n).symm '' childEntranceInterior hn hlarge i a) := by
  have ho := (coordHomeomorph n).symm.isOpenMap _ (childEntranceInterior_open hn hlarge i a)
  exact ho.measure_pos volume ((childEntranceInterior_connected hn hlarge i a).1.image _)

end RitzPk.PacketPacking

namespace RitzPk.Completion.HighDim.PacketParameters
open Set RitzMain.Analysis.Sobolev
variable {n k : ℕ} (p : PacketParameters (n+2) k)

/-- Literal bridge to the original `port` definition. Every closed base
coordinate and every boundary subface is retained. -/
theorem packing_port_base (a : Fin 2) :
    (PacketPacking.coordHomeomorph n) '' p.port a=PacketPacking.routingPortBase n a := by
  have hm (x : E (n+2)) : x ∈ p.port a ↔
      PacketPacking.splitCoord n x ∈ PacketPacking.routingPortBase n a := by
    unfold port PacketPacking.routingPortBase
    simp only [mem_setOf_eq, PacketPacking.splitCoord, normalCoordinate, packing_normalIndex]
    refine and_congr Iff.rfl (forall_congr' fun j : Fin (n+1) => ?_)
    rw [packing_tangentialIndex]
    by_cases hj0 : j=0
    · subst j
      simp only [Fin.val_zero,if_true,PacketPacking.portLower,PacketPacking.portUpper,abs_le]
      constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith
    · have hjv : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
      rw [if_neg hjv, PacketPacking.portLower, PacketPacking.portUpper, if_neg hj0, if_neg hj0]
      by_cases hjl : j=Fin.last n
      · have hjlast : j.val+1 = n+2-1 := by rw [hjl]; simp
        rw [if_pos hjlast, if_pos hjl, if_pos hjl]
      · have hjlast : j.val+1 ≠ n+2-1 := by
          intro he
          apply hjl
          apply Fin.ext
          rw [Fin.val_last]
          omega
        rw [if_neg hjlast, if_neg hjl, if_neg hjl, neg_div, abs_le]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (hm y).mp hy
  · intro hx
    refine ⟨PacketPacking.joinCoord n x,?_,PacketPacking.split_join n x⟩
    apply (hm _).mpr
    simpa only [PacketPacking.split_join] using hx

end RitzPk.Completion.HighDim.PacketParameters
