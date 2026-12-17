import RitzPk.Seeds.PacketChildCompression
import Mathlib.Analysis.Convex.PathConnected

noncomputable section
set_option autoImplicit false
namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev
open scoped BigOperators Topology

/-- The strict outer box, before removing the closed notch. -/
def outerBox (p M : ℕ) : Set (Ambient p) :=
  {x | (∀ j, |x.1 j| < parentWidth p M j) ∧ |x.2| < 2}

def outerClosedBox (p M : ℕ) : Set (Ambient p) :=
  rootBox p (parentWidth p M) 0 ×ˢ Icc (-2 : ℝ) 2

/-- The open mouth extends beyond the outer last-coordinate face.
Intersecting its complement with the closed box gives the actual closure. -/
def openMouth (p : ℕ) : Set (Ambient p) :=
  {x | 0 < x.2 ∧ x.2 < 1 ∧
    (∀ j : Fin p, |x.1 j.castSucc| < 2) ∧ 2 < x.1 (Fin.last p)}

theorem outerBox_convex (p M : ℕ) : Convex ℝ (outerBox p M) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro j
    change |a*x.1 j+b*y.1 j| < parentWidth p M j
    exact abs_lt.mpr ((convex_Ioo (-parentWidth p M j) (parentWidth p M j))
      (abs_lt.mp (hx.1 j)) (abs_lt.mp (hy.1 j)) ha hb hab)
  · change |a*x.2+b*y.2| < 2
    exact abs_lt.mpr ((convex_Ioo (-2 : ℝ) 2)
      (abs_lt.mp hx.2) (abs_lt.mp hy.2) ha hb hab)

theorem outerClosedBox_compact (p M : ℕ) : IsCompact (outerClosedBox p M) :=
  (rootBox_compact p (parentWidth p M) 0).prod isCompact_Icc

theorem rootOpen_subset_outerClosedBox (p M : ℕ) : rootOpen p M ⊆ outerClosedBox p M := by
  intro x hx
  exact ⟨fun j => by simpa [rootBox] using (hx.1 j).le,
    ⟨hx.2.1.1.le,hx.2.1.2.le⟩⟩

theorem closure_rootOpen_subset_outerClosedBox (p M : ℕ) :
    closure (rootOpen p M) ⊆ outerClosedBox p M :=
  closure_minimal (rootOpen_subset_outerClosedBox p M) (outerClosedBox_compact p M).isClosed

theorem physicalRoot_bounded (p M : ℕ) : Bornology.IsBounded (physicalRoot p M) := by
  have hK := (outerClosedBox_compact p M).image (coordHomeomorph p).symm.continuous
  apply hK.isBounded.subset
  intro x hx
  exact ⟨splitCoord p x,rootOpen_subset_outerClosedBox p M hx,join_split p x⟩

theorem root_lower_point {p M : ℕ} (hp : 0 < p) (hlarge : 100*100^p < M) :
    ((0 : Z p),(-1 : ℝ)) ∈ rootOpen p M := by
  have hM := (scale_small_of_large hp hlarge).2.2
  refine ⟨?_,by norm_num,?_⟩
  · intro j
    have h := halfWidth_ge_four p (M : ℝ) hM j
    simpa only [Pi.zero_apply,abs_zero] using (show 0 < parentWidth p M j by
      change 0 < halfWidth p (M : ℝ) j; linarith)
  · rintro ⟨_,h⟩
    norm_num at h

theorem physicalRoot_nonempty {p M : ℕ} (hp : 0 < p) (hlarge : 100*100^p < M) :
    (physicalRoot p M).Nonempty := by
  refine ⟨joinCoord p (0,-1),?_⟩
  change splitCoord p (joinCoord p (0,-1)) ∈ rootOpen p M
  rw [split_join]
  exact root_lower_point hp hlarge

/-- Contract a closed-box point toward any strict-box point. The strict
inequalities hold on the entire open segment, including every coordinate. -/
theorem strict_box_mix {p M : ℕ} {x a : Ambient p}
    (hx : x ∈ outerClosedBox p M) (ha : a ∈ outerBox p M)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (1-t) • x+t • a ∈ outerBox p M := by
  have h1 : 0 ≤ 1-t := by linarith
  constructor
  · intro j
    have hxc : |x.1 j| ≤ parentWidth p M j := by simpa [rootBox] using hx.1 j
    change |(1-t)*x.1 j+t*a.1 j| < parentWidth p M j
    calc
      _ ≤ |(1-t)*x.1 j|+|t*a.1 j| := abs_add_le _ _
      _ = (1-t)*|x.1 j|+t*|a.1 j| := by
        rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_pos ht]
      _ ≤ (1-t)*parentWidth p M j+t*|a.1 j| := by gcongr
      _ < (1-t)*parentWidth p M j+t*parentWidth p M j := by
        exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left (ha.1 j) ht)
      _ = parentWidth p M j := by ring
  · have hxc : |x.2| ≤ 2 := abs_le.mpr hx.2
    change |(1-t)*x.2+t*a.2| < 2
    calc
      _ ≤ |(1-t)*x.2|+|t*a.2| := abs_add_le _ _
      _ = (1-t)*|x.2|+t*|a.2| := by
        rw [abs_mul,abs_mul,abs_of_nonneg h1,abs_of_pos ht]
      _ ≤ (1-t)*2+t*|a.2| := by gcongr
      _ < (1-t)*2+t*2 := by exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left ha.2 ht)
      _ = 2 := by ring

/-- An explicit open-segment approach is enough; no regular-open identity
is used to place points on the root closure. -/
theorem mem_closure_root_of_mix {p M : ℕ} {x a : Ambient p}
    (h : ∀ t : ℝ, 0 < t → t < 1 → (1-t) • x+t • a ∈ rootOpen p M) :
    x ∈ closure (rootOpen p M) := by
  let f : ℝ → Ambient p := fun t => (1-t) • x+t • a
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hm : MapsTo f (Ioo (0 : ℝ) 1) (rootOpen p M) := fun t ht => h t ht.1 ht.2
  have hz : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl,by norm_num⟩
  simpa [f] using hm.closure hf hz

/-- The floor includes the complete closed port bases, including their
outer-mouth edges. Negative-normal contraction approaches all of them. -/
theorem floor_mem_root_closure {p M : ℕ} (hp : 0 < p)
    (hlarge : 100*100^p < M) {z : Z p}
    (hz : ∀ j, |z j| ≤ parentWidth p M j) :
    (z,(0 : ℝ)) ∈ closure (rootOpen p M) := by
  have ha : ((0 : Z p),(-1 : ℝ)) ∈ outerBox p M := by
    have h := root_lower_point hp hlarge
    exact ⟨h.1,by norm_num⟩
  have hx : (z,(0 : ℝ)) ∈ outerClosedBox p M :=
    ⟨fun j => by simpa [rootBox] using hz j,by norm_num⟩
  apply mem_closure_root_of_mix (a := ((0 : Z p),(-1 : ℝ)))
  intro t ht ht'
  have hb := strict_box_mix hx ha ht ht'
  refine ⟨hb.1,abs_lt.mp hb.2,?_⟩
  rintro ⟨_,hs⟩
  have hs0 : 0 ≤ -t := by simpa using hs.1
  linarith

theorem floor_mem_root_frontier {p M : ℕ} (hp : 0 < p)
    (hlarge : 100*100^p < M) {z : Z p}
    (hz : ∀ j, |z j| ≤ parentWidth p M j) (hn : z ∈ notchFootprint p) :
    (z,(0 : ℝ)) ∈ frontier (rootOpen p M) := by
  rw [frontier, (rootOpen_isOpen p M).interior_eq]
  refine ⟨floor_mem_root_closure hp hlarge hz,?_⟩
  intro hroot
  exact hroot.2.2 ⟨hn,by norm_num⟩

/-- The open notch mouth is disjoint from the closure, not just from the
open root. Its lack of an upper last-coordinate bound is intentional. -/
theorem openMouth_isOpen (p : ℕ) : IsOpen (openMouth p) := by
  have he : openMouth p = {x : Ambient p | 0 < x.2} ∩
      {x : Ambient p | x.2 < 1} ∩
      (⋂ j : Fin p, {x : Ambient p | |x.1 j.castSucc| < 2}) ∩
      {x : Ambient p | 2 < x.1 (Fin.last p)} := by
    ext x
    simp [openMouth,and_assoc]
  rw [he]
  exact (((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)).inter
    (isOpen_iInter_of_finite (fun j => isOpen_lt
      (((continuous_apply j.castSucc).comp continuous_fst).abs) continuous_const))).inter
    (isOpen_lt continuous_const ((continuous_apply (Fin.last p)).comp continuous_fst))

theorem rootOpen_disjoint_openMouth (p M : ℕ) : Disjoint (rootOpen p M) (openMouth p) := by
  apply Set.disjoint_left.mpr
  intro x hx hm
  apply hx.2.2
  refine ⟨⟨fun j => (hm.2.2.1 j).le,hm.2.2.2.le,?_⟩,hm.1.le,hm.2.1.le⟩
  have hl := hx.1 (Fin.last p)
  rw [parentWidth,halfWidth_last] at hl
  exact (le_abs_self _).trans hl.le

theorem closure_rootOpen_disjoint_openMouth (p M : ℕ) :
    Disjoint (closure (rootOpen p M)) (openMouth p) := by
  apply Set.disjoint_left.mpr
  intro x hx hm
  have hsubset : rootOpen p M ⊆ (openMouth p)ᶜ :=
    fun y hy hyM => Set.disjoint_left.mp (rootOpen_disjoint_openMouth p M) hy hyM
  exact (closure_minimal hsubset (openMouth_isOpen p).isClosed_compl hx) hm

/-- Every closed-box point which is not strictly in the open notch mouth
is approached from one of the actual root chambers. This includes all
outer-face and notch-wall interface points. -/
theorem closedBox_outside_openMouth_mem_closure {p M : ℕ} (hp : 0 < p)
    (hlarge : 100*100^p < M) {x : Ambient p}
    (hx : x ∈ outerClosedBox p M) (hm : x ∉ openMouth p) :
    x ∈ closure (rootOpen p M) := by
  have hwidth (j : Fin (p+1)) : 4 ≤ parentWidth p M j :=
    halfWidth_ge_four p (M : ℝ) (scale_small_of_large hp hlarge).2.2 j
  have hzero (s : ℝ) (hs : |s| < 2) : ((0 : Z p),s) ∈ outerBox p M := by
    refine ⟨?_,hs⟩
    intro j
    simpa only [Pi.zero_apply,abs_zero] using (show 0 < parentWidth p M j by
      linarith [hwidth j])
  by_cases hs0 : x.2 ≤ 0
  · apply mem_closure_root_of_mix (a := ((0 : Z p),(-1 : ℝ)))
    intro t ht ht'
    have hb := strict_box_mix hx (hzero (-1) (by norm_num)) ht ht'
    refine ⟨hb.1,abs_lt.mp hb.2,?_⟩
    rintro ⟨_,hs⟩
    have hs' : 0 ≤ (1-t)*x.2+t*(-1) := hs.1
    have hn : (1-t)*x.2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hs0
    linarith
  by_cases hs1 : 1 ≤ x.2
  · apply mem_closure_root_of_mix (a := ((0 : Z p),(3/2 : ℝ)))
    intro t ht ht'
    have hb := strict_box_mix hx (hzero (3/2) (by norm_num)) ht ht'
    refine ⟨hb.1,abs_lt.mp hb.2,?_⟩
    rintro ⟨_,hs⟩
    have hs' : (1-t)*x.2+t*(3/2) ≤ 1 := hs.2
    have hn := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ 1-t by linarith)
    nlinarith
  by_cases hl : x.1 (Fin.last p) ≤ 2
  · apply mem_closure_root_of_mix (a := ((0 : Z p),(-1 : ℝ)))
    intro t ht ht'
    have hb := strict_box_mix hx (hzero (-1) (by norm_num)) ht ht'
    refine ⟨hb.1,abs_lt.mp hb.2,?_⟩
    rintro ⟨hn,_⟩
    have hn' : 2 ≤ (1-t)*x.1 (Fin.last p)+t*0 := hn.2.1
    have hb' := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-t by linarith)
    nlinarith
  have hex : ∃ j : Fin p, 2 ≤ |x.1 j.castSucc| := by
    by_contra! hn
    exact hm ⟨lt_of_not_ge hs0,lt_of_not_ge hs1,hn,lt_of_not_ge hl⟩
  obtain ⟨j,hj⟩ := hex
  let c : ℝ := if 0 ≤ x.1 j.castSucc then 3 else -3
  let a : Ambient p := ((fun i => if i = j.castSucc then c else 0),-1)
  have hc : |c| = 3 := by dsimp [c]; split_ifs <;> norm_num
  have ha : a ∈ outerBox p M := by
    refine ⟨?_,by norm_num [a]⟩
    intro i
    by_cases hi : i = j.castSucc
    · simp only [a,hi,if_true,hc]
      linarith [hwidth j.castSucc]
    · simp only [a,hi,if_false,abs_zero]
      linarith [hwidth i]
  apply mem_closure_root_of_mix (a := a)
  intro t ht ht'
  have hb := strict_box_mix hx ha ht ht'
  refine ⟨hb.1,abs_lt.mp hb.2,?_⟩
  rintro ⟨hn,_⟩
  have hn' : |(1-t)*x.1 j.castSucc+t*c| ≤ 2 := by
    simpa [a] using hn.1 j
  by_cases hsign : 0 ≤ x.1 j.castSucc
  · have hj' : 2 ≤ x.1 j.castSucc := by simpa [abs_of_nonneg hsign] using hj
    have hc' : c = 3 := if_pos hsign
    rw [hc'] at hn'
    have hn'' := (abs_le.mp hn').2
    have hb' := mul_le_mul_of_nonneg_left hj' (show 0 ≤ 1-t by linarith)
    nlinarith
  · have hj' : x.1 j.castSucc ≤ -2 := by
      rw [abs_of_neg (lt_of_not_ge hsign)] at hj
      linarith
    have hc' : c = -3 := if_neg hsign
    rw [hc'] at hn'
    have hn'' := (abs_le.mp hn').1
    have hb' := mul_le_mul_of_nonneg_left hj' (show 0 ≤ 1-t by linarith)
    nlinarith

/-- Exact closure of the notched parent, including the missing open
mouth at the last outer face. This identity is needed for the detour
from a point in a child bounding box that lies in the open frame. -/
theorem closure_rootOpen_eq {p M : ℕ} (hp : 0 < p) (hlarge : 100*100^p < M) :
    closure (rootOpen p M) = outerClosedBox p M \ openMouth p := by
  ext x
  constructor
  · intro hx
    exact ⟨closure_rootOpen_subset_outerClosedBox p M hx,
      fun hm => Set.disjoint_left.mp (closure_rootOpen_disjoint_openMouth p M) hx hm⟩
  · intro hx
    exact closedBox_outside_openMouth_mem_closure hp hlarge hx.1 hx.2

end RitzPk.PacketPacking
