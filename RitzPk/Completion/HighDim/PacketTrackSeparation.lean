import RitzPk.Completion.HighDim.PacketConnectors

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open RitzPk.Completion.HighDim.PacketParameters (portCenter)
open Set RitzMain.Analysis.Sobolev
open RitzPk.Completion.HighDim
open scoped Topology Classical

variable {n M : ℕ} (hn : 0 < n) (hlarge : 100*100^n < M)

@[simp] theorem fullTrack_root (σ : Fin (childCount n M) → Bool) (a : Fin 2) :
    fullTrack hn σ (rootNetwork a)=outsideTrack hn (M := M) a := by
  fin_cases a <;> rfl

@[simp] theorem fullTrack_middle (σ : Fin (childCount n M) → Bool) :
    fullTrack hn σ 1=middleTrack hn σ := rfl

theorem fullTrack_compact (σ : Fin (childCount n M) → Bool) (a : Fin 3) :
    IsCompact (fullTrack hn σ a) := by
  fin_cases a
  · exact outsideTrack_compact hn 0
  · exact middleTrack_compact hn σ
  · exact outsideTrack_compact hn 1

include hlarge in
theorem fullTrack_connected (σ : Fin (childCount n M) → Bool) (a : Fin 3) :
    IsConnected (fullTrack hn σ a) := by
  fin_cases a
  · exact outsideTrack_connected hn hlarge 0
  · exact middleTrack_connected hn hlarge σ
  · exact outsideTrack_connected hn hlarge 1

theorem fullTrack_in_frame (σ : Fin (childCount n M) → Bool) (a : Fin 3) :
    fullTrack hn σ a ⊆ packetFrameProduct hn hlarge := by
  fin_cases a
  · exact outsideTrack_in_frame hn hlarge 0
  · exact middleTrack_in_frame hn hlarge σ
  · exact outsideTrack_in_frame hn hlarge 1

include hlarge in
theorem outsideTrack_bounds (a : Fin 2) {z : Ambient n}
    (hz : z ∈ outsideTrack hn (M := M) a) :
    ∃ x, z=routingPoint hn x (-portCenter a*routeY n M) 0 ∧ |x| ≤ routeX n M := by
  obtain ⟨x,hx,rfl⟩ := hz
  exact ⟨x,rfl,abs_le.mpr hx⟩

include hlarge in
theorem fullTrack_bounds (σ : Fin (childCount n M) → Bool) (a : Fin 3)
    {z : Ambient n} (hz : z ∈ fullTrack hn σ a) :
    ∃ x y, z=routingPoint hn x y 0 ∧ |x| ≤ routeX n M ∧ |y| ≤ routeY n M := by
  have hY := routeY_pos hn hlarge
  have hout : ∀ b : Fin 2, z ∈ outsideTrack hn (M := M) b →
      ∃ x y, z=routingPoint hn x y 0 ∧ |x| ≤ routeX n M ∧ |y| ≤ routeY n M := by
    intro b hb
    obtain ⟨x,rfl,hx⟩ := outsideTrack_bounds hn hlarge b hb
    refine ⟨x,-portCenter b*routeY n M,rfl,hx,?_⟩
    exact (show |-portCenter b*routeY n M|=routeY n M by
      rw [abs_mul,abs_neg,portCenter_abs,one_mul,abs_of_pos hY]).le
  fin_cases a
  · exact hout 0 hz
  · obtain ⟨x,y,rfl,hx,hy,hprotect⟩ := middleTrack_safe hn hlarge σ hz
    have h := routeY_bounds hn hlarge
    have ht := (scale_small_of_large hn hlarge).1
    exact ⟨x,y,rfl,hx.le,by linarith [h.2.1]⟩
  · exact hout 1 hz

include hlarge in
theorem fullTrack_normal (σ : Fin (childCount n M) → Bool) (a : Fin 3)
    {z : Ambient n} (hz : z ∈ fullTrack hn σ a) : z.2=0 := by
  obtain ⟨x,y,rfl,hrest⟩ := fullTrack_bounds hn hlarge σ a hz
  rfl

include hlarge in
theorem fullTrack_thin (σ : Fin (childCount n M) → Bool) (a : Fin 3)
    {z : Ambient n} (hz : z ∈ fullTrack hn σ a) :
    |z.2| < scale M*routingSlabWidth M/4 := by
  rw [fullTrack_normal hn hlarge σ a hz,abs_zero]
  exact div_pos (mul_pos (scale_small_of_large hn hlarge).1
    (routingSlabWidth_bounds hn hlarge).1) (by norm_num)

include hlarge in
theorem fullTracks_projected_disjoint (σ : Fin (childCount n M) → Bool) :
    Pairwise (fun a b : Fin 3 => Disjoint (Prod.fst '' fullTrack hn σ a)
      (Prod.fst '' fullTrack hn σ b)) := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first
    | exact False.elim (hab rfl)
    | exact outsideTracks_projected_disjoint hn hlarge (by decide : (0 : Fin 2)≠1)
    | exact outsideTracks_projected_disjoint hn hlarge (by decide : (1 : Fin 2)≠0)
    | exact middle_outside_projected_disjoint hn hlarge σ 0
    | exact middle_outside_projected_disjoint hn hlarge σ 1
    | exact (middle_outside_projected_disjoint hn hlarge σ 0).symm
    | exact (middle_outside_projected_disjoint hn hlarge σ 1).symm

include hlarge in
theorem planeRoutePoint_last_lt_one {x y : ℝ} (hy : |y| ≤ routeY n M) :
    planeRoutePoint hn x y (Fin.last n) < 1 := by
  rw [planeRoutePoint_last]
  split_ifs with he
  · have hb := routeY_planar_small hn hlarge he
    linarith [le_abs_self y]
  · norm_num

include hn hlarge in
theorem middleHeight_entrance_clearance : 2*scale M < routeMiddleHeight n M := by
  have ht := (scale_small_of_large hn hlarge).1
  have hw := halfWidth_ge_four n (M : ℝ) (scale_small_of_large hn hlarge).2.2 0
  change 4 ≤ parentWidth n M 0 at hw
  unfold routeMiddleHeight
  nlinarith [mul_le_mul_of_nonneg_left hw ht.le]

include hlarge in
theorem fullTrack_rootEntrance_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (a : Fin 3) (b : Fin 2) :
    Disjoint (Prod.fst '' fullTrack hn σ a) (Prod.fst '' rootEntrance n M b) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,huz⟩ ⟨v,hv,hvz⟩
  obtain ⟨x,y,rfl,hx,hy⟩ := fullTrack_bounds hn hlarge σ a hu
  have he := congrFun (huz.trans hvz.symm) (Fin.last n)
  have hl := planeRoutePoint_last_lt_one hn hlarge (x := x) hy
  have hb := (rootEntrance_last hn b hv).1
  change planeRoutePoint hn x y (Fin.last n)=v.1 (Fin.last n) at he
  linarith

theorem middleTrack_childEntrance_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (i : Fin (childCount n M)) (b : Fin 2) :
    Disjoint (Prod.fst '' middleTrack hn σ) (Prod.fst '' childEntrance hn hlarge i b) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,huz⟩ ⟨v,hv,hvz⟩
  obtain ⟨x,y,rfl,hx,hy,hprotect⟩ := middleTrack_safe hn hlarge σ hu
  have he := huz.trans hvz.symm
  have hex := congrFun he 0
  have hey := congrFun he (routingSecond hn)
  change x=v.1 0 at hex
  change y=v.1 (routingSecond hn) at hey
  have hc := (childEntrance_routing_coordinates hn hlarge i b hv).1
  have hs := (childEntrance_second_bounds hn hlarge i b hv).2
  have ht := (scale_small_of_large hn hlarge).1
  have hnear : |x-center n M i| ≤ 8*scale M := by
    rw [hex]
    exact abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩
  have hm := hprotect i hnear
  rw [← hey,hm,middleHeight_abs hn hlarge] at hs
  linarith [middleHeight_entrance_clearance hn hlarge]

theorem outsideTrack_childEntrance_projected_disjoint
    (a b : Fin 2) (i : Fin (childCount n M)) :
    Disjoint (Prod.fst '' outsideTrack hn (M := M) a)
      (Prod.fst '' childEntrance hn hlarge i b) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,huz⟩ ⟨v,hv,hvz⟩
  obtain ⟨x,rfl,hx⟩ := outsideTrack_bounds hn hlarge a hu
  have he := congrFun (huz.trans hvz.symm) (routingSecond hn)
  change -portCenter a*routeY n M=v.1 (routingSecond hn) at he
  have hs := (childEntrance_second_bounds hn hlarge i b hv).2
  rw [← he,abs_mul,abs_neg,portCenter_abs,one_mul,abs_of_pos (routeY_pos hn hlarge)] at hs
  have h := routeY_bounds hn hlarge
  have ht := (scale_small_of_large hn hlarge).1
  linarith [h.2.1,middleHeight_entrance_clearance hn hlarge]

theorem fullTrack_childEntrance_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (a : Fin 3)
    (i : Fin (childCount n M)) (b : Fin 2) :
    Disjoint (Prod.fst '' fullTrack hn σ a) (Prod.fst '' childEntrance hn hlarge i b) := by
  fin_cases a
  · exact outsideTrack_childEntrance_projected_disjoint hn hlarge 0 b i
  · exact middleTrack_childEntrance_projected_disjoint hn hlarge σ i b
  · exact outsideTrack_childEntrance_projected_disjoint hn hlarge 1 b i

theorem middleHeight_of_outside (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) (ha : childNetwork (σ i) a≠1) :
    middleHeight σ i.val=portCenter a*routeMiddleHeight n M := by
  cases hs : σ i <;> fin_cases a <;>
    simp [middleHeight,extendedStage_val,hs,childNetwork,portCenter] at *

include hlarge in
theorem childConnector_middle_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (i : Fin (childCount n M))
    (a : Fin 2) (ha : childNetwork (σ i) a≠1) :
    Disjoint (Prod.fst '' childConnector hn σ i a) (Prod.fst '' middleTrack hn σ) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,huz⟩ ⟨v,hv,hvz⟩
  obtain ⟨x,y,s,rfl,hx,hs,hsign,hy,hmid⟩ := childConnector_bounds hn hlarge σ i a hu
  obtain ⟨x',y',rfl,hx',hy',hprotect⟩ := middleTrack_safe hn hlarge σ hv
  have hex := congrFun (huz.trans hvz.symm) 0
  have hey := congrFun (huz.trans hvz.symm) (routingSecond hn)
  change x=x' at hex
  change y=y' at hey
  subst x'
  subst y'
  have hm := hprotect i (connector_first_inside hn hlarge hx).2
  rw [hm,middleHeight_of_outside σ i a ha] at hsign
  have ht := (scale_small_of_large hn hlarge).1
  have hH := (routeY_bounds hn hlarge).1
  fin_cases a <;> norm_num [portCenter] at hsign <;> linarith

include hlarge in
theorem childConnector_outside_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (i : Fin (childCount n M))
    (a b : Fin 2) (ha : childNetwork (σ i) a≠rootNetwork b) :
    Disjoint (Prod.fst '' childConnector hn σ i a) (Prod.fst '' outsideTrack hn (M := M) b) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,huz⟩ ⟨v,hv,hvz⟩
  obtain ⟨x,y,s,rfl,hx,hs,hsign,hy,hmid⟩ := childConnector_bounds hn hlarge σ i a hu
  obtain ⟨x',rfl,hx'⟩ := outsideTrack_bounds hn hlarge b hv
  have hey := congrFun (huz.trans hvz.symm) (routingSecond hn)
  change y= -portCenter b*routeY n M at hey
  have ht := (scale_small_of_large hn hlarge).1
  have hY := routeY_pos hn hlarge
  by_cases hab : a=b
  · subst b
    have hm : childNetwork (σ i) a=1 := by
      by_contra hm
      exact ha (connectorHeight_outside σ i a hm).2
    have hb := hmid hm
    rw [hey,abs_mul,abs_neg,portCenter_abs,one_mul,abs_of_pos hY] at hb
    have h := routeY_bounds hn hlarge
    linarith [h.2.1]
  · rw [hey] at hsign
    fin_cases a <;> fin_cases b <;> norm_num [portCenter] at * <;> linarith

include hlarge in
theorem childConnector_wrong_track_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (i : Fin (childCount n M))
    (a : Fin 2) (b : Fin 3) (ha : childNetwork (σ i) a≠b) :
    Disjoint (Prod.fst '' childConnector hn σ i a) (Prod.fst '' fullTrack hn σ b) := by
  fin_cases b
  · exact childConnector_outside_projected_disjoint hn hlarge σ i a 0 ha
  · exact childConnector_middle_projected_disjoint hn hlarge σ i a ha
  · exact childConnector_outside_projected_disjoint hn hlarge σ i a 1 ha

include hlarge in
/-- Interior planar carriers avoid every complete root detour. -/
theorem rootRoute_planar_interior_projected_disjoint (a : Fin 2) (S : Set (Ambient n))
    (hS : ∀ z ∈ S, ∃ x y s, z=routingPoint hn x y s ∧
      |x| < routeX n M ∧ |y| ≤ routeY n M) :
    Disjoint (Prod.fst '' rootRoute hn (M := M) a) (Prod.fst '' S) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,huz⟩ ⟨v,hv,hvz⟩
  obtain ⟨x,y,s,rfl,hx,hy⟩ := hS v hv
  have he := huz.trans hvz.symm
  rcases rootRoute_in_corridors hn hlarge a hu with ho|hr
  · have hf : routeX n M ≤ portCenter a*u.1 0 := ho.2
    have hx' := congrFun he 0
    change u.1 0=x at hx'
    rw [hx'] at hf
    have hab : portCenter a*x ≤ |x| := by
      calc
        _ ≤ |portCenter a*x| := le_abs_self _
        _ = |x| := by rw [abs_mul,portCenter_abs,one_mul]
    linarith
  · have hl : u.1 (Fin.last n)=3/2 := hr.1.2
    have hy' := congrFun he (Fin.last n)
    change u.1 (Fin.last n)=planeRoutePoint hn x y (Fin.last n) at hy'
    linarith [planeRoutePoint_last_lt_one hn hlarge (x := x) hy]

include hlarge in
theorem rootRoute_middle_projected_disjoint (σ : Fin (childCount n M) → Bool) (a : Fin 2) :
    Disjoint (Prod.fst '' rootRoute hn (M := M) a) (Prod.fst '' middleTrack hn σ) := by
  apply rootRoute_planar_interior_projected_disjoint hn hlarge a
  intro z hz
  obtain ⟨x,y,rfl,hx,hy,hprotect⟩ := middleTrack_safe hn hlarge σ hz
  have ht := (scale_small_of_large hn hlarge).1
  have hb := routeY_bounds hn hlarge
  exact ⟨x,y,0,rfl,hx,by linarith [hb.2.1]⟩

include hlarge in
theorem rootRoute_childConnector_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (a b : Fin 2) (i : Fin (childCount n M)) :
    Disjoint (Prod.fst '' rootRoute hn (M := M) a) (Prod.fst '' childConnector hn σ i b) := by
  apply rootRoute_planar_interior_projected_disjoint hn hlarge a
  intro z hz
  obtain ⟨x,y,s,rfl,hx,hs,hsign,hy,hmid⟩ := childConnector_bounds hn hlarge σ i b hz
  exact ⟨x,y,s,rfl,(connector_first_inside hn hlarge hx).1,hy⟩

/-- The first leg stays on its own outside-track height; all rise/reset
legs have first coordinate strictly beyond the track end; the final
leg stays on the roof.  This uses the actual finite vertex list. -/
theorem rootRoute_three_sheets (a : Fin 2) : rootRoute hn (M := M) a ⊆
    ({z | z.1 (routingSecond hn)= -portCenter a*routeY n M} ∪
      {z | z.1 0=portCenter a*(routeX n M+1)}) ∪
        {z | z.1 (Fin.last n)=3/2} := by
  let A : Set (Ambient n) := (projectedCoordinate n (routingSecond hn)) ⁻¹'
    {-portCenter a*routeY n M}
  let B : Set (Ambient n) := (projectedCoordinate n 0) ⁻¹'
    {portCenter a*(routeX n M+1)}
  let C : Set (Ambient n) := (projectedCoordinate n (Fin.last n)) ⁻¹' {(3/2 : ℝ)}
  have hA : Convex ℝ A := (convex_singleton _).linear_preimage _
  have hB : Convex ℝ B := (convex_singleton _).linear_preimage _
  have hC : Convex ℝ C := (convex_singleton _).linear_preimage _
  have ha0 : rootRouteStart hn (M := M) a ∈ A :=
    routingPoint_second hn (portCenter a*routeX n M) (-portCenter a*routeY n M) 0
  have ha1 : rootRouteOutside hn (M := M) a ∈ A :=
    routingPoint_second hn (portCenter a*(routeX n M+1)) (-portCenter a*routeY n M) 0
  have hb1 : rootRouteOutside hn (M := M) a ∈ B :=
    planeRoutePoint_first hn (portCenter a*(routeX n M+1)) (-portCenter a*routeY n M)
  have hb2 : rootRouteReset (n := n) (M := M) a ∈ B :=
    roofRoutePoint_first (n := n) (portCenter a*(routeX n M+1)) 0
  have hb3 : rootRouteRoof (n := n) (M := M) a ∈ B :=
    roofRoutePoint_first (n := n) (portCenter a*(routeX n M+1)) (3/2)
  have hc3 : rootRouteRoof (n := n) (M := M) a ∈ C :=
    roofRoutePoint_last hn (portCenter a*(routeX n M+1)) (3/2)
  have hc4 : rootRouteTip (n := n) (M := M) a ∈ C := by
    change entranceTip n a (3/2) (Fin.last n)=3/2
    simp [entranceTip,last_ne_first hn]
  have hs01 : segment ℝ (rootRouteStart hn (M := M) a) (rootRouteOutside hn (M := M) a) ⊆ (A∪B)∪C :=
    (hA.segment_subset ha0 ha1).trans (fun _ hz => Or.inl (Or.inl hz))
  have hs12 : segment ℝ (rootRouteOutside hn (M := M) a) (rootRouteReset (n := n) (M := M) a) ⊆ (A∪B)∪C :=
    (hB.segment_subset hb1 hb2).trans (fun _ hz => Or.inl (Or.inr hz))
  have hs13 : segment ℝ (rootRouteOutside hn (M := M) a) (rootRouteRoof (n := n) (M := M) a) ⊆ (A∪B)∪C :=
    (hB.segment_subset hb1 hb3).trans (fun _ hz => Or.inl (Or.inr hz))
  have hs23 : segment ℝ (rootRouteReset (n := n) (M := M) a) (rootRouteRoof (n := n) (M := M) a) ⊆ (A∪B)∪C :=
    (hB.segment_subset hb2 hb3).trans (fun _ hz => Or.inl (Or.inr hz))
  have hs34 : segment ℝ (rootRouteRoof (n := n) (M := M) a) (rootRouteTip (n := n) (M := M) a) ⊆ (A∪B)∪C :=
    (hC.segment_subset hc3 hc4).trans (fun _ hz => Or.inr hz)
  have hs4 : {rootRouteTip (n := n) (M := M) a} ⊆ (A∪B)∪C :=
    singleton_subset_iff.mpr (Or.inr hc4)
  change rootRoute hn (M := M) a ⊆ (A∪B)∪C
  unfold rootRoute rootRouteVertices
  split_ifs <;> simp only [closedPolyline]
  · exact union_subset hs01 (union_subset hs13 (union_subset hs34 hs4))
  · exact union_subset hs01 (union_subset hs12 (union_subset hs23 (union_subset hs34 hs4)))

include hlarge in
theorem rootRoute_other_outside_projected_disjoint (a b : Fin 2) (hab : a≠b) :
    Disjoint (Prod.fst '' rootRoute hn (M := M) a) (Prod.fst '' outsideTrack hn (M := M) b) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,huz⟩ ⟨v,hv,hvz⟩
  obtain ⟨x,rfl,hx⟩ := outsideTrack_bounds hn hlarge b hv
  have he := huz.trans hvz.symm
  rcases rootRoute_three_sheets hn a hu with (hs|hs)|hs
  · have hy := congrFun he (routingSecond hn)
    change u.1 (routingSecond hn)= -portCenter b*routeY n M at hy
    have hY := routeY_pos hn hlarge
    rw [hs] at hy
    fin_cases a <;> fin_cases b <;> norm_num [portCenter] at * <;> linarith
  · have hx' := congrFun he 0
    change u.1 0=x at hx'
    rw [hs] at hx'
    rw [← hx',abs_mul,portCenter_abs,one_mul,
      abs_of_pos (by have := routeX_gt_one hn hlarge; linarith : 0<routeX n M+1)] at hx
    linarith
  · have hl := congrFun he (Fin.last n)
    change u.1 (Fin.last n) = 3/2 at hs
    change u.1 (Fin.last n)=planeRoutePoint hn x (-portCenter b*routeY n M) (Fin.last n) at hl
    have hy : |-portCenter b*routeY n M| ≤ routeY n M := by
      exact (show |-portCenter b*routeY n M|=routeY n M by
        rw [abs_mul,abs_neg,portCenter_abs,one_mul,abs_of_pos (routeY_pos hn hlarge)]).le
    linarith [planeRoutePoint_last_lt_one hn hlarge (x := x) hy]

include hlarge in
theorem rootRoute_wrong_track_projected_disjoint
    (σ : Fin (childCount n M) → Bool) (a : Fin 2) (b : Fin 3) (hab : rootNetwork a≠b) :
    Disjoint (Prod.fst '' rootRoute hn (M := M) a) (Prod.fst '' fullTrack hn σ b) := by
  have hne0 : rootNetwork a≠0 → a≠0 := by intro h he; subst a; exact h rfl
  have hne2 : rootNetwork a≠2 → a≠1 := by intro h he; subst a; exact h rfl
  fin_cases b
  · exact rootRoute_other_outside_projected_disjoint hn hlarge a 0 (hne0 hab)
  · exact rootRoute_middle_projected_disjoint hn hlarge σ a
  · exact rootRoute_other_outside_projected_disjoint hn hlarge a 1 (hne2 hab)

end RitzPk.PacketPacking
