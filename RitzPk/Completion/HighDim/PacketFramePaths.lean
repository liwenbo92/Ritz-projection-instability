import RitzPk.Completion.HighDim.PacketFrameCoordinates

/-!
# Explicit paths in the actual notched frame

The lower slab, upper parent-notch detour and child open-mouth detour are
handled separately. No vertical passage through the root notch is used.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev
open scoped BigOperators Topology

variable {p M : ℕ} (hp : 0 < p) (hlarge : 100*100^p < M)

private theorem segment_subset_of_mix {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} {x y : E}
    (h : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → (1-t) • x+t • y ∈ S) :
    segment ℝ x y ⊆ S := by
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩
  simpa only [AffineMap.lineMap_apply_module] using h t ht

def lowerSlab : Set (Ambient p) :=
  {x | x ∈ outerBox p M ∧ x.2 < -2*scale M}

theorem lowerSlab_convex : Convex ℝ (lowerSlab (p := p) (M := M)) := by
  intro x hx y hy a b ha hb hab
  refine ⟨outerBox_convex p M hx.1 hy.1 ha hb hab,?_⟩
  change a*x.2+b*y.2 < -2*scale M
  exact (convex_Iio (-2*scale M)) hx.2 hy.2 ha hb hab

theorem lowerSlab_subset_frame : lowerSlab (p := p) (M := M) ⊆ packetFrameProduct hp hlarge := by
  intro x hx
  have ht := (scale_small_of_large hp hlarge).1
  refine ⟨⟨hx.1.1,abs_lt.mp hx.1.2,?_⟩,?_⟩
  · rintro ⟨_,hs⟩
    linarith [hx.2,hs.1]
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have hb := closedChildProduct_subset_box hp hlarge i hi
    linarith [hx.2,hb.2.1]

include hp hlarge in
theorem lower_point_mem_lowerSlab :
    ((0 : Z p),(-1 : ℝ)) ∈ lowerSlab (p := p) (M := M) := by
  have ht := (scale_small_of_large hp hlarge).2.1
  exact ⟨⟨(root_lower_point hp hlarge).1,by norm_num⟩,by linarith⟩

theorem lowerSlab_join_lower {x : Ambient p} (hx : x ∈ lowerSlab (p := p) (M := M)) :
    JoinedIn (packetFrameProduct hp hlarge) x ((0 : Z p),(-1 : ℝ)) := by
  apply JoinedIn.of_segment_subset
  exact ((lowerSlab_convex (p := p) (M := M)).segment_subset
    hx (lower_point_mem_lowerSlab hp hlarge)).trans (lowerSlab_subset_frame hp hlarge)

/-- Vertical descent is used only when the fixed projection avoids every
child box and, if it lies over the parent notch, starts below its floor. -/
theorem outside_projections_join_lower {x : Ambient p}
    (hx : x ∈ rootOpen p M)
    (hout : ∀ i : Fin (childCount p M), x.1 ∉ projectedBox p M i 0)
    (hsafe : x.1 ∈ notchFootprint p → x.2 < 0) :
    JoinedIn (packetFrameProduct hp hlarge) x ((0 : Z p),(-1 : ℝ)) := by
  let b : Ambient p := (x.1,-1)
  have hb : b ∈ lowerSlab (p := p) (M := M) := by
    have ht := (scale_small_of_large hp hlarge).2.1
    exact ⟨⟨hx.1,by norm_num [b]⟩,by dsimp [b]; linarith⟩
  have hxB : x ∈ outerBox p M := ⟨hx.1,abs_lt.mpr hx.2.1⟩
  have hsegment : segment ℝ x b ⊆ packetFrameProduct hp hlarge := by
    apply segment_subset_of_mix
    intro t ht
    let w : Ambient p := (1-t) • x+t • b
    have hwB : w ∈ outerBox p M := outerBox_convex p M hxB hb.1
      (by linarith [ht.2]) ht.1 (by ring)
    have hwz : w.1 = x.1 := by
      funext j
      change (1-t)*x.1 j+t*x.1 j = x.1 j
      ring
    refine ⟨⟨hwB.1,abs_lt.mp hwB.2,?_⟩,?_⟩
    · rintro ⟨hn,hs⟩
      rw [hwz] at hn
      have hxneg := hsafe hn
      have hneg : w.2 < 0 := by
        change (1-t)*x.2+t*(-1) < 0
        have h := (convex_Iio (0 : ℝ)) hxneg (by norm_num : (-1 : ℝ) < 0)
          (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)
        exact h
      linarith [hs.1]
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      have hpj := (closedChildProduct_subset_box hp hlarge i hi).1
      rw [hwz] at hpj
      exact hout i hpj
  exact (JoinedIn.of_segment_subset hsegment).trans (lowerSlab_join_lower hp hlarge hb)

/-- The upper point moves tangentially to last coordinate -2 first.
The original notch disjunction is preserved during this whole segment. -/
theorem above_children_join_lower {x : Ambient p} (hx : x ∈ packetFrameProduct hp hlarge)
    (hs : 2*scale M < x.2) :
    JoinedIn (packetFrameProduct hp hlarge) x ((0 : Z p),(-1 : ℝ)) := by
  have ht := (scale_small_of_large hp hlarge).1
  let a : Ambient p := (Function.update x.1 (Fin.last p) (-2),x.2)
  have haB : a ∈ outerBox p M := by
    refine ⟨?_,abs_lt.mpr hx.1.2.1⟩
    intro j
    by_cases hj : j = Fin.last p
    · subst j
      norm_num [a,Function.update_self,parentWidth,halfWidth_last]
    · simpa [a,hj] using hx.1.1 j
  have hxB : x ∈ outerBox p M := ⟨hx.1.1,abs_lt.mpr hx.1.2.1⟩
  have hsegment : segment ℝ x a ⊆ packetFrameProduct hp hlarge := by
    apply segment_subset_of_mix
    intro t ht01
    let w : Ambient p := (1-t) • x+t • a
    have hwB : w ∈ outerBox p M := outerBox_convex p M hxB haB
      (by linarith [ht01.2]) ht01.1 (by ring)
    have hws : w.2 = x.2 := by change (1-t)*x.2+t*x.2=x.2; ring
    have hprefix (j : Fin p) : w.1 j.castSucc = x.1 j.castSucc := by
      have hj : j.castSucc ≠ Fin.last p := Fin.castSucc_ne_last j
      change (1-t)*x.1 j.castSucc+t*(Function.update x.1 (Fin.last p) (-2)) j.castSucc = _
      rw [Function.update_of_ne hj]
      ring
    refine ⟨⟨hwB.1,abs_lt.mp hwB.2,?_⟩,?_⟩
    · rintro ⟨hn,hs01⟩
      rw [hws] at hs01
      apply hx.1.2.2
      refine ⟨⟨?_,?_,?_⟩,hs01⟩
      · intro j
        rw [← hprefix j]; exact hn.1 j
      · have hwl : 2 ≤ (1-t)*x.1 (Fin.last p)+t*(-2) := by
          simpa only [w,a,Prod.smul_fst,Prod.fst_add,Pi.smul_apply,Pi.add_apply,
            smul_eq_mul,Function.update_self] using hn.2.1
        by_contra! hxl
        have hlt := (convex_Iio (2 : ℝ)) hxl (by norm_num : (-2 : ℝ) < 2)
          (show 0 ≤ 1-t by linarith [ht01.2]) ht01.1 (by ring : 1-t+t=1)
        exact (not_lt_of_ge hwl) hlt
      · have h := hx.1.1 (Fin.last p)
        rw [parentWidth,halfWidth_last] at h
        exact (le_abs_self _).trans h.le
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      have hb := (closedChildProduct_subset_box hp hlarge i hi).2.2
      rw [hws] at hb
      linarith
  have ha := hsegment (right_mem_segment ℝ x a)
  have haout (i : Fin (childCount p M)) : a.1 ∉ projectedBox p M i 0 := by
    intro hi
    have he : a.1 ∈ projectedBox p M i (2*scale M) := by
      intro j
      exact (hi j).trans (by linarith)
    have hl := expanded_last_small hp (show 0 < M by omega)
      (scale_small_of_large hp hlarge).2.1 i he
    norm_num [a] at hl
  have hasafe : a.1 ∈ notchFootprint p → a.2 < 0 := by
    intro hn
    have h := hn.2.1
    norm_num [a] at h
  exact (JoinedIn.of_segment_subset hsegment).trans
    (outside_projections_join_lower hp hlarge ha.1 haout hasafe)

/-- Increase the local last coordinate to 5, leaving every other local
coordinate unchanged. It exits through the *open* child notch mouth. -/
def mouthExit (y : Ambient p) : Ambient p :=
  (Function.update y.1 (Fin.last p) 5,y.2)

theorem mouth_mix_mem {y : Ambient p} (hy : y ∈ openMouth p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1-t) • y+t • mouthExit y ∈ openMouth p := by
  have hs : ((1-t) • y+t • mouthExit y).2 = y.2 := by
    change (1-t)*y.2+t*y.2=y.2
    ring
  refine ⟨?_,?_,?_,?_⟩
  · rw [hs]; exact hy.1
  · rw [hs]; exact hy.2.1
  · intro j
    have hj : j.castSucc ≠ Fin.last p := Fin.castSucc_ne_last j
    have he : ((1-t) • y+t • mouthExit y).1 j.castSucc = y.1 j.castSucc := by
      simp only [mouthExit,Prod.smul_fst,Prod.fst_add,Pi.smul_apply,Pi.add_apply,
        smul_eq_mul,Function.update_of_ne hj]
      ring
    rw [he]
    exact hy.2.2.1 j
  · simp only [mouthExit,Prod.smul_fst,Prod.fst_add,Pi.smul_apply,Pi.add_apply,
      smul_eq_mul,Function.update_self]
    exact (convex_Ioi (2 : ℝ)) hy.2.2.2 (by norm_num : (2 : ℝ) < 5)
      (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)

/-- The complete mouth path stays inside the enlarged projected box.
That enclosure is disjoint from every other enlarged child box. -/
theorem mouth_mix_projected (i : Fin (childCount p M)) {y : Ambient p}
    (hyB : y ∈ outerClosedBox p M) (hyM : y ∈ openMouth p)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (childProduct hp hlarge i ((1-t) • y+t • mouthExit y)).1 ∈
      projectedBox p M i (2*scale M) := by
  have hscale := (scale_small_of_large hp hlarge).1
  have hbase := (childProduct_outer_subset_box hp hlarge i ⟨y,hyB,rfl⟩).1
  rw [childProduct_apply]
  intro j
  refine Fin.cases ?_ (fun a => ?_) j
  · have hyhi : y.1 (Fin.last p) ≤ 4 := by
      have h := hyB.1 (Fin.last p)
      simp only [rootBox,parentWidth,halfWidth_last,add_zero] at h
      exact (le_abs_self _).trans h
    have hylow := hyM.2.2.2
    have hval : |(1-t)*y.1 (Fin.last p)+t*5| ≤ 5 := by
      apply abs_le.mpr
      constructor
      · have h := mul_nonneg (show 0 ≤ 1-t by linarith [ht.2]) (show 0 ≤ y.1 (Fin.last p) by linarith)
        nlinarith [ht.1]
      · have h := mul_le_mul_of_nonneg_left hyhi (show 0 ≤ 1-t by linarith [ht.2])
        nlinarith [ht.1,ht.2]
    simp only [childTangential,Fin.cases_zero,projectedWidth,if_true,mouthExit,
      Prod.smul_fst,Prod.fst_add,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
      Function.update_self]
    rw [add_sub_cancel_left,abs_mul,abs_of_pos hscale]
    nlinarith [mul_le_mul_of_nonneg_left hval hscale.le]
  · have he : ((1-t) • y+t • mouthExit y).1 a.castSucc = y.1 a.castSucc := by
      have hj : a.castSucc ≠ Fin.last p := Fin.castSucc_ne_last a
      simp only [mouthExit,Prod.smul_fst,Prod.fst_add,Pi.smul_apply,Pi.add_apply,
        smul_eq_mul,Function.update_of_ne hj]
      ring
    have h := hbase a.succ
    rw [childProduct_apply] at h
    change |scale M*(coordSign p a.succ.castSucc*
      ((1-t) • y+t • mouthExit y).1 a.castSucc)-0| ≤ _
    rw [he]
    exact h.trans (by linarith)

/-- An actual frame point inside a child's closed bounding box escapes
through that child's open mouth, then descends in the clear gap. -/
theorem child_mouth_join_lower {x : Ambient p} (hx : x ∈ packetFrameProduct hp hlarge)
    (i : Fin (childCount p M)) (hxi : x ∈ closedChildBox (M := M) i) :
    JoinedIn (packetFrameProduct hp hlarge) x ((0 : Z p),(-1 : ℝ)) := by
  have ht := (scale_small_of_large hp hlarge).1
  let y := (childProduct hp hlarge i).symm x
  have hyB : y ∈ outerClosedBox p M := by
    apply childProduct_preimage_box hp hlarge i
    simpa [y] using hxi
  have hyM : y ∈ openMouth p := child_box_sdiff_closedChild hp hlarge hxi
    (fun hi => hx.2 (mem_iUnion.mpr ⟨i,hi⟩))
  let e := childProduct hp hlarge i (mouthExit y)
  have hsegment : segment ℝ x e ⊆ packetFrameProduct hp hlarge := by
    apply segment_subset_of_mix
    intro t ht01
    let v := (1-t) • y+t • mouthExit y
    have heq : (1-t) • x+t • e = childProduct hp hlarge i v := by
      rw [childProduct_mix hp hlarge i y (mouthExit y) (1-t) t (by ring)]
      simp [y,e]
    rw [heq]
    have hvM : v ∈ openMouth p := mouth_mix_mem hyM ht01
    have hvP := mouth_mix_projected hp hlarge i hyB hyM ht01
    have hvs : (childProduct hp hlarge i v).2 = scale M*y.2 := by
      rw [childProduct_apply]
      change scale M*((1-t)*y.2+t*y.2)=scale M*y.2
      ring
    have hs0 : 0 < scale M*y.2 := mul_pos ht hyM.1
    have hs1 : scale M*y.2 < scale M := by nlinarith [hyM.2.1]
    refine ⟨⟨expanded_inside_parent hp hlarge i hvP,?_,?_⟩,?_⟩
    · rw [hvs]
      have hsmall := (scale_small_of_large hp hlarge).2.1
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨hn,_⟩
      have hlast := expanded_avoids_notch hp hlarge i hvP
      linarith [hn.2.1]
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      by_cases hij : i = j
      · subst j
        obtain ⟨w,hw,he⟩ := hj
        have hwv : w=v := (childProduct hp hlarge i).injective he
        exact Set.disjoint_left.mp (closure_rootOpen_disjoint_openMouth p M) (hwv ▸ hw) hvM
      · have hjP := (closedChildProduct_subset_box hp hlarge j hj).1
        have hjE : (childProduct hp hlarge i v).1 ∈ projectedBox p M j (2*scale M) := by
          intro a
          exact (hjP a).trans (by linarith)
        exact Set.disjoint_left.mp (expanded_disjoint (show 0 < M by omega) hij) hvP hjE
  have heF := hsegment (right_mem_segment ℝ x e)
  have heP : e.1 ∈ projectedBox p M i (2*scale M) := by
    simpa [e] using mouth_mix_projected hp hlarge i hyB hyM
      (t := 1) (by constructor <;> norm_num)
  have heout (j : Fin (childCount p M)) : e.1 ∉ projectedBox p M j 0 := by
    intro hj
    by_cases hij : i = j
    · subst j
      have hj0 := hj 0
      have he0 : e.1 0 = center p M i+scale M*5 := by
        simp [e,childProduct_apply,childTangential,mouthExit]
      change |e.1 0-center p M i| ≤ 4*scale M+0 at hj0
      rw [he0,add_sub_cancel_left,abs_of_pos (by positivity),add_zero] at hj0
      linarith
    · have hjE : e.1 ∈ projectedBox p M j (2*scale M) := by
        intro a
        exact (hj a).trans (by linarith)
      exact Set.disjoint_left.mp (expanded_disjoint (show 0 < M by omega) hij) heP hjE
  have hesafe : e.1 ∈ notchFootprint p → e.2 < 0 := by
    intro hn
    have hlast := expanded_avoids_notch hp hlarge i heP
    have hbad : False := by linarith [hn.2.1]
    exact hbad.elim
  exact (JoinedIn.of_segment_subset hsegment).trans
    (outside_projections_join_lower hp hlarge heF.1 heout hesafe)

/-- The source's three cases cover every interface as well as every
interior point: above the children, below them, or in the closed slab. -/
theorem packetFrameProduct_join_lower {x : Ambient p}
    (hx : x ∈ packetFrameProduct hp hlarge) :
    JoinedIn (packetFrameProduct hp hlarge) x ((0 : Z p),(-1 : ℝ)) := by
  by_cases hsupper : 2*scale M < x.2
  · exact above_children_join_lower hp hlarge hx hsupper
  by_cases hslower : x.2 < -2*scale M
  · exact lowerSlab_join_lower hp hlarge ⟨⟨hx.1.1,abs_lt.mpr hx.1.2.1⟩,hslower⟩
  by_cases hproj : ∃ i : Fin (childCount p M), x.1 ∈ projectedBox p M i 0
  · obtain ⟨i,hi⟩ := hproj
    exact child_mouth_join_lower hp hlarge hx i
      ⟨hi,le_of_not_gt hslower,le_of_not_gt hsupper⟩
  · have hout : ∀ i : Fin (childCount p M), x.1 ∉ projectedBox p M i 0 := by
      intro i hi
      exact hproj ⟨i,hi⟩
    have hsafe : x.1 ∈ notchFootprint p → x.2 < 0 := by
      intro hn
      by_contra! hs
      have hsmall := (scale_small_of_large hp hlarge).2.1
      exact hx.1.2.2 ⟨hn,hs,by linarith [le_of_not_gt hsupper]⟩
    exact outside_projections_join_lower hp hlarge hx.1 hout hsafe

theorem packetFrameProduct_pathConnected : IsPathConnected (packetFrameProduct hp hlarge) := by
  rw [isPathConnected_iff]
  refine ⟨⟨(0,-1),lowerSlab_subset_frame hp hlarge (lower_point_mem_lowerSlab hp hlarge)⟩,?_⟩
  intro x hx y hy
  exact (packetFrameProduct_join_lower hp hlarge hx).trans
    (packetFrameProduct_join_lower hp hlarge hy).symm

theorem packetFrame_connected : IsConnected (packetFrame hp hlarge) := by
  have h := (packetFrameProduct_pathConnected hp hlarge).image (coordHomeomorph p).symm.continuous
  have he : (coordHomeomorph p).symm '' packetFrameProduct hp hlarge = packetFrame hp hlarge := by
    rw [← packetFrame_split_image hp hlarge]
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      simpa using hy
    · intro hx
      exact ⟨(coordHomeomorph p) x,⟨x,hx,rfl⟩,(coordHomeomorph p).symm_apply_apply x⟩
  rw [he] at h
  exact h.isConnected

end RitzPk.PacketPacking
