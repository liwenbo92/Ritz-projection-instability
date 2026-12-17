import RitzPk.Completion.HighDim.PacketEntrances
import Mathlib.Analysis.Convex.Topology

/-!
# Explicit outside root detours, including two tangential dimensions

The lower right route first passes beyond the right ends of all tracks;
the upper left route first passes beyond their left ends. Only there do
they rise toward the root entrance tips. In tangential dimension two the
rise uses the second coordinate. In higher tangential dimensions it
first resets the second coordinate and then uses the last coordinate.

The closed polygonal routes below lie in the actual open packet frame.
No assertion about generic avoidance of planar arcs is used.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open RitzPk.Completion.HighDim.PacketParameters (portCenter)
open Set RitzMain.Analysis.Sobolev
open RitzPk.Completion.HighDim
open scoped Topology

/-- A finite closed polygonal chain. Keeping the initial vertex separate
makes nonemptiness and endpoint-overlap connectedness explicit. -/
def closedPolyline {V : Type*} [AddCommGroup V] [Module ℝ V] : V → List V → Set V
  | x, [] => {x}
  | x, y::ys => segment ℝ x y ∪ closedPolyline y ys

theorem closedPolyline_start {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : V) (xs : List V) : x ∈ closedPolyline x xs := by
  cases xs with
  | nil => exact mem_singleton x
  | cons y ys => exact Or.inl (left_mem_segment ℝ x y)

theorem closedPolyline_compact {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V) (xs : List V) : IsCompact (closedPolyline x xs) := by
  induction xs generalizing x with
  | nil => exact isCompact_singleton
  | cons y ys ih =>
      have hs : IsCompact (segment ℝ x y) := by
        rw [segment_eq_image']
        exact isCompact_Icc.image (by fun_prop)
      exact hs.union (ih y)

theorem closedPolyline_connected {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : V) (xs : List V) : IsConnected (closedPolyline x xs) := by
  induction xs generalizing x with
  | nil => exact isConnected_singleton
  | cons y ys ih =>
      refine ⟨⟨x,Or.inl (left_mem_segment ℝ x y)⟩,?_⟩
      exact IsPreconnected.union y (right_mem_segment ℝ x y) (closedPolyline_start y ys)
        (convex_segment (𝕜 := ℝ) x y).isPreconnected (ih y).2

theorem closedPolyline_mem_of_mem {V : Type*} [AddCommGroup V] [Module ℝ V]
    (x : V) (xs : List V) {y : V} (hy : y ∈ xs) : y ∈ closedPolyline x xs := by
  induction xs generalizing x with
  | nil => simp at hy
  | cons z zs ih =>
      rcases List.mem_cons.mp hy with he|he
      · subst y
        exact Or.inl (right_mem_segment ℝ x z)
      · exact Or.inr (ih z he)

theorem closedPolyline_subset_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    (S : Set V) (hS : Convex ℝ S) (x : V) (xs : List V) (hx : x ∈ S)
    (hxs : ∀ y ∈ xs, y ∈ S) : closedPolyline x xs ⊆ S := by
  induction xs generalizing x with
  | nil => exact singleton_subset_iff.mpr hx
  | cons y ys ih =>
      have hy : y ∈ S := hxs y (by simp)
      exact union_subset (hS.segment_subset hx hy)
        (ih y hy (fun z hz => hxs z (by simp [hz])))

variable {n M : ℕ} (hn : 0 < n) (hlarge : 100*100^n < M)

def routeX (n M : ℕ) : ℝ := parentWidth n M 0/2+1
def routeY (n M : ℕ) : ℝ := scale M*parentWidth n M 0+8*scale M
def routeMiddleHeight (n M : ℕ) : ℝ := scale M*parentWidth n M 0+4*scale M

def planeRoutePoint (x y : ℝ) (j : Fin (n+1)) : ℝ :=
  if j=0 then x else if j=routingSecond hn then y else 0

def roofRoutePoint (n : ℕ) (x z : ℝ) (j : Fin (n+1)) : ℝ :=
  if j=0 then x else if j=Fin.last n then z else 0

def projectedCoordinate (n : ℕ) (j : Fin (n+1)) : Ambient n →ₗ[ℝ] ℝ where
  toFun x := x.1 j
  map_add' x y := rfl
  map_smul' a x := rfl

def outsideRootCorridor (a : Fin 2) : Set (Ambient n) :=
  outerBox n M ∩ (projectedCoordinate n (Fin.last n)) ⁻¹' Iic (3/2 : ℝ) ∩
    (portCenter a • projectedCoordinate n 0) ⁻¹' Ici (routeX n M)

def roofRootCorridor (a : Fin 2) : Set (Ambient n) :=
  outerBox n M ∩ (projectedCoordinate n (Fin.last n)) ⁻¹' {(3/2 : ℝ)} ∩
    (portCenter a • projectedCoordinate n 0) ⁻¹' Ici (1 : ℝ)

theorem outsideRootCorridor_convex (a : Fin 2) : Convex ℝ (outsideRootCorridor (n := n) (M := M) a) :=
  ((outerBox_convex n M).inter ((convex_Iic (3/2 : ℝ)).linear_preimage _)).inter
    ((convex_Ici (routeX n M)).linear_preimage _)

theorem roofRootCorridor_convex (a : Fin 2) : Convex ℝ (roofRootCorridor (n := n) (M := M) a) :=
  ((outerBox_convex n M).inter ((convex_singleton (3/2 : ℝ)).linear_preimage _)).inter
    ((convex_Ici (1 : ℝ)).linear_preimage _)

theorem portCenter_sq (a : Fin 2) : (portCenter a)^2=1 := by
  unfold portCenter
  split_ifs <;> norm_num

include hn hlarge in
theorem rootRoute_width_margin : routeX n M+1 < parentWidth n M 0 := by
  have hpow : (1 : ℕ) ≤ 100^n := one_le_pow₀ (by decide)
  have h100 : 100 < M := by nlinarith
  have hMR : (100 : ℝ) < M := by exact_mod_cast h100
  have hbase : 1 < (M : ℝ)/100 := by linarith
  have hp := pow_le_pow_right₀ hbase.le (Nat.succ_le_of_lt hn)
  have hp' : (M : ℝ)/100 ≤ ((M : ℝ)/100)^n := by simpa only [pow_one] using hp
  change 4*((M : ℝ)/100)^n/2+1+1 < 4*((M : ℝ)/100)^n
  linarith

include hn hlarge in
theorem routeX_gt_one : 1 < routeX n M := by
  have hw := halfWidth_ge_four n (M : ℝ) (scale_small_of_large hn hlarge).2.2 0
  change 1 < 4*((M : ℝ)/100)^n/2+1
  simpa only [halfWidth,Fin.val_zero,Nat.sub_zero] using (show
    1 < halfWidth n M 0/2+1 by linarith)

include hlarge in
theorem routeY_bounds : 0 < routeMiddleHeight n M ∧
    routeMiddleHeight n M+4*scale M=routeY n M ∧
    routeY n M < parentWidth n M (routingSecond hn)/2 := by
  have ht := scale_small_of_large hn hlarge
  have hM : 0 < (M : ℝ) := by exact_mod_cast (show 0<M by omega)
  have hs : scale M*parentWidth n M 0=parentWidth n M (routingSecond hn)/100 := by
    exact halfWidth_succ n (M : ℝ) hM (⟨0,hn⟩ : Fin n)
  have hw := halfWidth_ge_four n (M : ℝ) ht.2.2 (routingSecond hn)
  have hw0 := halfWidth_ge_four n (M : ℝ) ht.2.2 0
  change 4 ≤ parentWidth n M (routingSecond hn) at hw
  change 4 ≤ parentWidth n M 0 at hw0
  have hw0pos : 0 < parentWidth n M 0 := by linarith
  dsimp [routeMiddleHeight,routeY]
  have hscale := ht.1
  refine ⟨by positivity,by ring,?_⟩
  rw [hs]
  nlinarith [ht.2.1]

include hn hlarge in
/-- At physical dimension three, the outside tracks are below height
one; the repaired root roof at height 3/2 is strictly above all of them. -/
theorem routeY_planar_small (he : n=1) : routeY n M < 1 := by
  subst n
  have ht := scale_small_of_large hn hlarge
  have hM : 0 < (M : ℝ) := by exact_mod_cast (show 0<M by omega)
  have hprod : (M : ℝ)*scale M=1 := by simp [scale,ne_of_gt hM]
  have hscale : scale M ≤ 1/100 := by
    have h := mul_le_mul_of_nonneg_right ht.2.2 ht.1.le
    rw [hprod] at h
    linarith
  have hs : scale M*parentWidth 1 M 0=4/100 := by
    have h := halfWidth_succ 1 (M : ℝ) hM (0 : Fin 1)
    simpa [parentWidth,halfWidth,scale] using h
  unfold routeY
  rw [hs]
  linarith

theorem routingSecond_ne_first : routingSecond hn ≠ 0 := Fin.succ_ne_zero _

theorem routingSecond_eq_last_iff : routingSecond hn=Fin.last n ↔ n=1 := by
  constructor
  · intro he
    have hv := congrArg Fin.val he
    simpa [routingSecond] using hv.symm
  · intro he
    apply Fin.ext
    simp [routingSecond,he]

theorem planeRoutePoint_first (x y : ℝ) : planeRoutePoint hn x y 0=x := by
  simp [planeRoutePoint]

theorem roofRoutePoint_first (x z : ℝ) : roofRoutePoint n x z 0=x := by
  simp [roofRoutePoint]

include hn in
theorem roofRoutePoint_last (x z : ℝ) : roofRoutePoint n x z (Fin.last n)=z := by
  simp [roofRoutePoint,last_ne_first hn]

theorem planeRoutePoint_last (x y : ℝ) :
    planeRoutePoint hn x y (Fin.last n)=if n=1 then y else 0 := by
  have he : (Fin.last n=routingSecond hn) ↔ n=1 := by
    rw [eq_comm,routingSecond_eq_last_iff]
  simp [planeRoutePoint,last_ne_first hn,he]

include hlarge in
theorem planeRoutePoint_in_outer {x y s : ℝ}
    (hx : |x| < parentWidth n M 0)
    (hy : |y| < parentWidth n M (routingSecond hn)) (hs : |s| < 2) :
    (planeRoutePoint hn x y,s) ∈ outerBox n M := by
  refine ⟨?_,hs⟩
  intro j
  by_cases hj0 : j=0
  · simpa only [planeRoutePoint,hj0,if_true] using hx
  · by_cases hj1 : j=routingSecond hn
    · simpa only [planeRoutePoint,hj1,routingSecond_ne_first hn,if_false,if_true] using hy
    · have hw := halfWidth_ge_four n (M : ℝ) (scale_small_of_large hn hlarge).2.2 j
      simp only [planeRoutePoint,hj0,hj1,if_false,abs_zero]
      change 0 < halfWidth n M j
      linarith

include hn hlarge in
theorem roofRoutePoint_in_outer {x z s : ℝ}
    (hx : |x| < parentWidth n M 0) (hz : |z| < 4) (hs : |s| < 2) :
    (roofRoutePoint n x z,s) ∈ outerBox n M := by
  refine ⟨?_,hs⟩
  intro j
  by_cases hj0 : j=0
  · simpa only [roofRoutePoint,hj0,if_true] using hx
  · by_cases hjl : j=Fin.last n
    · simpa only [roofRoutePoint,hjl,last_ne_first hn,if_false,if_true,parentWidth,halfWidth_last] using hz
    · have hw := halfWidth_ge_four n (M : ℝ) (scale_small_of_large hn hlarge).2.2 j
      simp only [roofRoutePoint,hj0,hjl,if_false,abs_zero]
      change 0 < halfWidth n M j
      linarith

theorem frame_of_outer_last_small {x : Ambient n} (hx : x ∈ outerBox n M)
    (hlast : x.1 (Fin.last n) < 2)
    (hchildren : ∀ i, x.1 ∉ projectedBox n M i 0) :
    x ∈ packetFrameProduct hn hlarge := by
  refine ⟨⟨hx.1,abs_lt.mp hx.2,?_⟩,?_⟩
  · intro hnch
    linarith [hnch.1.2.1]
  · intro hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    exact hchildren i (closedChildProduct_subset_box hn hlarge i hi).1

theorem outsideRootCorridor_in_frame (a : Fin 2) :
    outsideRootCorridor (n := n) (M := M) a ⊆ packetFrameProduct hn hlarge := by
  rintro x ⟨⟨hx,hlast⟩,hfirst⟩
  apply frame_of_outer_last_small hn hlarge hx (by change x.1 (Fin.last n) ≤ 3/2 at hlast; linarith)
  intro i hi
  have hb := hi 0
  simp only [projectedWidth,if_true,add_zero] at hb
  have hc := center_margin hn hlarge i
  have ht := (scale_small_of_large hn hlarge).1
  have hz : |x.1 0| ≤ |x.1 0-center n M i|+|center n M i| := by
    simpa only [sub_add_cancel] using abs_add_le (x.1 0-center n M i) (center n M i)
  have hs : portCenter a*x.1 0 ≤ |x.1 0| := by
    calc
      _ ≤ |portCenter a*x.1 0| := le_abs_self _
      _ = |x.1 0| := by rw [abs_mul,portCenter_abs,one_mul]
  change routeX n M ≤ portCenter a*x.1 0 at hfirst
  unfold routeX at hfirst
  change |center n M i|+10*scale M < parentWidth n M 0/2 at hc
  linarith

theorem roofRootCorridor_in_frame (a : Fin 2) :
    roofRootCorridor (n := n) (M := M) a ⊆ packetFrameProduct hn hlarge := by
  rintro x ⟨⟨hx,hlast⟩,hfirst⟩
  have hl : x.1 (Fin.last n)=3/2 := hlast
  apply frame_of_outer_last_small hn hlarge hx (by rw [hl]; norm_num)
  intro i hi
  have ht := scale_small_of_large hn hlarge
  have he : x.1 ∈ projectedBox n M i (2*scale M) := by
    intro j
    exact (hi j).trans (by linarith [ht.1])
  have hb := expanded_last_small hn (show 0<M by omega) ht.2.1 i he
  rw [hl] at hb
  norm_num at hb

def rootRouteStart (a : Fin 2) : Ambient n :=
  (planeRoutePoint hn (portCenter a*routeX n M) (-portCenter a*routeY n M),0)

def rootRouteOutside (a : Fin 2) : Ambient n :=
  (planeRoutePoint hn (portCenter a*(routeX n M+1)) (-portCenter a*routeY n M),0)

def rootRouteReset (a : Fin 2) : Ambient n :=
  (roofRoutePoint n (portCenter a*(routeX n M+1)) 0,0)

def rootRouteRoof (a : Fin 2) : Ambient n :=
  (roofRoutePoint n (portCenter a*(routeX n M+1)) (3/2),0)

def rootRouteTip (a : Fin 2) : Ambient n :=
  (entranceTip n a (3/2),-routingDepth M)

def rootRouteVertices (a : Fin 2) : List (Ambient n) :=
  if n=1 then [rootRouteOutside hn (M := M) a,rootRouteRoof (n := n) (M := M) a,rootRouteTip (n := n) (M := M) a]
  else [rootRouteOutside hn (M := M) a,rootRouteReset (n := n) (M := M) a,
    rootRouteRoof (n := n) (M := M) a,rootRouteTip (n := n) (M := M) a]

def rootRoute (a : Fin 2) : Set (Ambient n) :=
  closedPolyline (rootRouteStart hn (M := M) a) (rootRouteVertices hn (M := M) a)

include hlarge in
theorem rootRoute_track_vertex (a : Fin 2) (q : ℝ) (hq0 : routeX n M ≤ q)
    (hq1 : q ≤ routeX n M+1) :
    (planeRoutePoint hn (portCenter a*q) (-portCenter a*routeY n M),0) ∈
      outsideRootCorridor (n := n) (M := M) a := by
  have hx := routeX_gt_one hn hlarge
  have hm := rootRoute_width_margin hn hlarge
  have hy := routeY_bounds hn hlarge
  have ht := (scale_small_of_large hn hlarge).1
  have hY : 0 < routeY n M := by linarith [hy.1,hy.2.1]
  refine ⟨⟨planeRoutePoint_in_outer hn hlarge ?_ ?_ (by norm_num),?_⟩,?_⟩
  · rw [abs_mul,portCenter_abs,one_mul,abs_of_pos (by linarith : 0<q)]
    exact hq1.trans_lt hm
  · rw [abs_mul,abs_neg,portCenter_abs,one_mul,abs_of_pos hY]
    have hw := halfWidth_ge_four n (M : ℝ) (scale_small_of_large hn hlarge).2.2 (routingSecond hn)
    change 4 ≤ parentWidth n M (routingSecond hn) at hw
    linarith [hy.2.2]
  · change planeRoutePoint hn (portCenter a*q) (-portCenter a*routeY n M) (Fin.last n) ≤ 3/2
    rw [planeRoutePoint_last]
    split_ifs with he
    · have hb := routeY_planar_small hn hlarge he
      have hab : |-portCenter a*routeY n M|=routeY n M := by
        rw [abs_mul,abs_neg,portCenter_abs,one_mul,abs_of_pos hY]
      linarith [le_abs_self (-portCenter a*routeY n M)]
    · norm_num
  · change routeX n M ≤ portCenter a*planeRoutePoint hn (portCenter a*q) (-portCenter a*routeY n M) 0
    rw [planeRoutePoint_first,← mul_assoc,← pow_two,portCenter_sq,one_mul]
    exact hq0

include hn hlarge in
theorem rootRoute_roof_vertex (a : Fin 2) (z : ℝ) (hz : 0 ≤ z) (hz' : z ≤ 3/2) :
    (roofRoutePoint n (portCenter a*(routeX n M+1)) z,0) ∈ outsideRootCorridor (n := n) (M := M) a := by
  have hx := routeX_gt_one hn hlarge
  refine ⟨⟨roofRoutePoint_in_outer hn hlarge ?_ ?_ (by norm_num),?_⟩,?_⟩
  · rw [abs_mul,portCenter_abs,one_mul,abs_of_pos (by linarith : 0<routeX n M+1)]
    exact rootRoute_width_margin hn hlarge
  · rw [abs_of_nonneg hz]
    linarith
  · change roofRoutePoint n _ z (Fin.last n) ≤ 3/2
    rwa [roofRoutePoint_last hn]
  · change routeX n M ≤ portCenter a*roofRoutePoint n (portCenter a*(routeX n M+1)) z 0
    rw [roofRoutePoint_first,← mul_assoc,← pow_two,portCenter_sq,one_mul]
    linarith

include hn hlarge in
theorem rootRoute_roof_start (a : Fin 2) : rootRouteRoof (n := n) (M := M) a ∈ roofRootCorridor (n := n) (M := M) a := by
  have h := rootRoute_roof_vertex hn hlarge a (3/2) (by norm_num) le_rfl
  refine ⟨⟨h.1.1,?_⟩,?_⟩
  · change roofRoutePoint n _ _ (Fin.last n)=3/2
    exact roofRoutePoint_last hn _ _
  · have hx := routeX_gt_one hn hlarge
    exact (le_of_lt hx).trans h.2

include hn hlarge in
theorem rootRoute_tip_in_roof (a : Fin 2) : rootRouteTip (n := n) (M := M) a ∈ roofRootCorridor (n := n) (M := M) a := by
  have he : entranceTip n a (3/2)=roofRoutePoint n (portCenter a) (3/2) := rfl
  have hx := routeX_gt_one hn hlarge
  have hm := rootRoute_width_margin hn hlarge
  have hd := routingDepth_bounds hn hlarge
  have ht := scale_small_of_large hn hlarge
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [rootRouteTip,he]
    apply roofRoutePoint_in_outer hn hlarge
    · rw [portCenter_abs]
      linarith
    · norm_num
    · rw [abs_neg,abs_of_pos hd.1]
      linarith [hd.2.2,ht.2.1]
  · change entranceTip n a (3/2) (Fin.last n)=3/2
    rw [he]
    exact roofRoutePoint_last hn _ _
  · change 1 ≤ portCenter a*entranceTip n a (3/2) 0
    simp only [entranceTip,if_true,← pow_two,portCenter_sq,le_rfl]

include hlarge in
/-- The repaired outside route is a compact connected subset of the
actual frame, with its specified root apex included. -/
theorem rootRoute_in_corridors (a : Fin 2) : rootRoute hn (M := M) a ⊆
    outsideRootCorridor (n := n) (M := M) a ∪ roofRootCorridor (n := n) (M := M) a := by
  have h0 := rootRoute_track_vertex hn hlarge a (routeX n M) le_rfl (by linarith)
  have h1 := rootRoute_track_vertex hn hlarge a (routeX n M+1) (by linarith) le_rfl
  have h2 := rootRoute_roof_vertex hn hlarge a 0 le_rfl (by norm_num)
  have h3 := rootRoute_roof_vertex hn hlarge a (3/2) (by norm_num) le_rfl
  have h4 := rootRoute_roof_start hn hlarge a
  have h5 := rootRoute_tip_in_roof hn hlarge a
  have hs01 := ((outsideRootCorridor_convex a).segment_subset h0 h1).trans
    (subset_union_left : outsideRootCorridor (n := n) (M := M) a ⊆
      outsideRootCorridor (n := n) (M := M) a ∪ roofRootCorridor (n := n) (M := M) a)
  have hs12 := ((outsideRootCorridor_convex a).segment_subset h1 h2).trans
    (subset_union_left : outsideRootCorridor (n := n) (M := M) a ⊆
      outsideRootCorridor (n := n) (M := M) a ∪ roofRootCorridor (n := n) (M := M) a)
  have hs13 := ((outsideRootCorridor_convex a).segment_subset h1 h3).trans
    (subset_union_left : outsideRootCorridor (n := n) (M := M) a ⊆
      outsideRootCorridor (n := n) (M := M) a ∪ roofRootCorridor (n := n) (M := M) a)
  have hs23 := ((outsideRootCorridor_convex a).segment_subset h2 h3).trans
    (subset_union_left : outsideRootCorridor (n := n) (M := M) a ⊆
      outsideRootCorridor (n := n) (M := M) a ∪ roofRootCorridor (n := n) (M := M) a)
  have hs35 := ((roofRootCorridor_convex a).segment_subset h4 h5).trans
    (subset_union_right : roofRootCorridor (n := n) (M := M) a ⊆
      outsideRootCorridor (n := n) (M := M) a ∪ roofRootCorridor (n := n) (M := M) a)
  have hs5 : {rootRouteTip (n := n) (M := M) a} ⊆
      outsideRootCorridor (n := n) (M := M) a ∪ roofRootCorridor (n := n) (M := M) a :=
    singleton_subset_iff.mpr (Or.inr h5)
  unfold rootRoute rootRouteVertices
  split_ifs <;> simp only [closedPolyline]
  · exact union_subset hs01 (union_subset hs13 (union_subset hs35 hs5))
  · exact union_subset hs01 (union_subset hs12 (union_subset hs23 (union_subset hs35 hs5)))

theorem rootRoute_in_frame (a : Fin 2) : rootRoute hn (M := M) a ⊆ packetFrameProduct hn hlarge :=
  (rootRoute_in_corridors hn hlarge a).trans
    (union_subset (outsideRootCorridor_in_frame hn hlarge a) (roofRootCorridor_in_frame hn hlarge a))

theorem rootRoute_compact (a : Fin 2) : IsCompact (rootRoute hn (M := M) a) :=
  closedPolyline_compact _ _

theorem rootRoute_connected (a : Fin 2) : IsConnected (rootRoute hn (M := M) a) :=
  closedPolyline_connected _ _

include hlarge in
/-- All vertices have normal coordinate zero or minus the entrance
depth. Convexity of that closed linear strip controls every point on
every segment, not merely the vertices. -/
theorem rootRoute_normal_bounds (a : Fin 2) {x : Ambient n}
    (hx : x ∈ rootRoute hn (M := M) a) : -routingDepth M ≤ x.2 ∧ x.2 ≤ 0 := by
  let L : Ambient n →ₗ[ℝ] ℝ :=
    { toFun := Prod.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S : Set (Ambient n) := L ⁻¹' Icc (-routingDepth M) 0
  have hS : Convex ℝ S := (convex_Icc (-routingDepth M) (0 : ℝ)).linear_preimage L
  have hd := (routingDepth_bounds hn hlarge).1
  have hzero : -routingDepth M ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0 := ⟨by linarith,le_rfl⟩
  have htip : -routingDepth M ≤ -routingDepth M ∧ -routingDepth M ≤ 0 := ⟨le_rfl,by linarith⟩
  have hstart : rootRouteStart hn (M := M) a ∈ S := hzero
  have hvertices : ∀ y ∈ rootRouteVertices hn (M := M) a, y ∈ S := by
    unfold rootRouteVertices
    split_ifs
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl
      · exact hzero
      · exact hzero
      · exact htip
    · intro y hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl
      · exact hzero
      · exact hzero
      · exact hzero
      · exact htip
  exact closedPolyline_subset_convex S hS _ _ hstart hvertices hx

include hlarge in
theorem rootRoute_thin (a : Fin 2) {x : Ambient n}
    (hx : x ∈ closure (rootRoute hn (M := M) a)) :
    |x.2| < scale M*routingSlabWidth M/4 := by
  rw [(rootRoute_compact hn a).isClosed.closure_eq] at hx
  have hs := rootRoute_normal_bounds hn hlarge a hx
  have hd := routingDepth_bounds hn hlarge
  have ht := (scale_small_of_large hn hlarge).1
  have hw := (routingSlabWidth_bounds hn hlarge).1
  have hab : |x.2| ≤ routingDepth M := abs_le.mpr ⟨hs.1,by linarith [hs.2]⟩
  nlinarith [mul_pos ht hw]

theorem rootRoute_contains_tip (a : Fin 2) : rootRouteTip (n := n) (M := M) a ∈ rootRoute hn (M := M) a := by
  apply closedPolyline_mem_of_mem
  unfold rootRouteVertices
  split_ifs <;> simp

include hlarge in
/-- The entire right route has first coordinate at least one, and the
entire left route has first coordinate at most minus one. -/
theorem rootRoute_signed_first (a : Fin 2) {x : Ambient n} (hx : x ∈ rootRoute hn (M := M) a) :
    1 ≤ portCenter a*x.1 0 := by
  rcases rootRoute_in_corridors hn hlarge a hx with ho|hr
  · exact (routeX_gt_one hn hlarge).le.trans ho.2
  · exact hr.2

include hlarge in
theorem rootRoute_projected_disjoint : Pairwise (fun a b : Fin 2 =>
    Disjoint (Prod.fst '' closure (rootRoute hn (M := M) a))
      (Prod.fst '' closure (rootRoute hn (M := M) b))) := by
  intro a b hab
  rw [(rootRoute_compact hn a).isClosed.closure_eq,(rootRoute_compact hn b).isClosed.closure_eq]
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have h1 := rootRoute_signed_first hn hlarge a hx
  have h2 := rootRoute_signed_first hn hlarge b hy
  rw [hxz] at h1
  rw [hyz] at h2
  fin_cases a <;> fin_cases b <;> norm_num [portCenter] at * <;> linarith

/-- The complete outside root routes avoid every closed projected child
entrance, including the width-five mouth-to-tip portions. -/
theorem rootRoute_childEntrance_projected_disjoint (a b : Fin 2) (i : Fin (childCount n M)) :
    Disjoint (Prod.fst '' closure (rootRoute hn (M := M) a))
      (Prod.fst '' childEntrance hn hlarge i b) := by
  rw [(rootRoute_compact hn a).isClosed.closure_eq]
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have hb := childEntrance_projected hn hlarge i b hy
  rw [hyz] at hb
  rcases rootRoute_in_corridors hn hlarge a hx with ho|hr
  · have hf := ho.2
    change routeX n M ≤ portCenter a*x.1 0 at hf
    rw [hxz] at hf
    have hz0 := hb 0
    simp only [projectedWidth,if_true] at hz0
    have hc := center_margin hn hlarge i
    have ht := (scale_small_of_large hn hlarge).1
    have hz : |z 0| ≤ |z 0-center n M i|+|center n M i| := by
      simpa only [sub_add_cancel] using abs_add_le (z 0-center n M i) (center n M i)
    have hs : portCenter a*z 0 ≤ |z 0| := by
      calc
        _ ≤ |portCenter a*z 0| := le_abs_self _
        _ = |z 0| := by rw [abs_mul,portCenter_abs,one_mul]
    unfold routeX at hf
    change |center n M i|+10*scale M < parentWidth n M 0/2 at hc
    linarith
  · have hl : x.1 (Fin.last n)=3/2 := hr.1.2
    rw [hxz] at hl
    have ht := scale_small_of_large hn hlarge
    have hlast := expanded_last_small hn (show 0<M by omega) ht.2.1 i hb
    rw [hl] at hlast
    norm_num at hlast

include hlarge in
theorem rootRoute_other_rootEntrance_projected_disjoint (a b : Fin 2) (hab : a ≠ b) :
    Disjoint (Prod.fst '' closure (rootRoute hn (M := M) a)) (Prod.fst '' rootEntrance n M b) := by
  rw [(rootRoute_compact hn a).isClosed.closure_eq]
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have h1 := rootRoute_signed_first hn hlarge a hx
  have h2 := portPyramid_first b (3/2) (-routingDepth M) hy
  rw [hxz] at h1
  rw [hyz] at h2
  fin_cases a <;> fin_cases b <;> norm_num [portCenter] at * <;> linarith

end RitzPk.PacketPacking
