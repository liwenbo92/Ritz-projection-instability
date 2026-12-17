import RitzPk.Completion.HighDim.PacketTracks

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open RitzPk.Completion.HighDim.PacketParameters (portCenter)
open Set RitzMain.Analysis.Sobolev
open RitzPk.Completion.HighDim
open scoped Topology Classical

variable {n M : ℕ} (hn : 0 < n) (hlarge : 100*100^n < M)

def routingRectangle (L R a b s t : ℝ) : Set (Ambient n) :=
  {z | (∀ j, j≠0 → j≠routingSecond hn → z.1 j=0) ∧
    z.1 0 ∈ Icc L R ∧ z.1 (routingSecond hn) ∈ Icc a b ∧ z.2 ∈ Icc s t}

theorem routingRectangle_convex (L R a b s t : ℝ) :
    Convex ℝ (routingRectangle hn L R a b s t) := by
  intro x hx y hy u v hu hv huv
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj0 hj1
    change u*x.1 j+v*y.1 j=0
    rw [hx.1 j hj0 hj1,hy.1 j hj0 hj1]
    ring
  · exact (convex_Icc L R) hx.2.1 hy.2.1 hu hv huv
  · exact (convex_Icc a b) hx.2.2.1 hy.2.2.1 hu hv huv
  · exact (convex_Icc s t) hx.2.2.2 hy.2.2.2 hu hv huv

theorem routingPoint_mem_rectangle {L R a b s t x y z : ℝ}
    (hx : x ∈ Icc L R) (hy : y ∈ Icc a b) (hz : z ∈ Icc s t) :
    routingPoint hn x y z ∈ routingRectangle hn L R a b s t := by
  refine ⟨?_,by simpa using hx,by simpa using hy,hz⟩
  intro j hj0 hj1
  simp [routingPoint,planeRoutePoint,hj0,hj1]

theorem routingRectangle_point {L R a b s t : ℝ} {z : Ambient n}
    (hz : z ∈ routingRectangle hn L R a b s t) :
    z=routingPoint hn (z.1 0) (z.1 (routingSecond hn)) z.2 := by
  apply Prod.ext
  · funext j
    by_cases hj0 : j=0
    · subst j
      simp
    · by_cases hj1 : j=routingSecond hn
      · subst j
        simp
      · simp [routingPoint,planeRoutePoint,hj0,hj1,hz.1 j hj0 hj1]
  · rfl

def connectorHeight (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) : ℝ :=
  if σ i then (if a.val=0 then -routeMiddleHeight n M else routeY n M)
  else (if a.val=0 then -routeY n M else routeMiddleHeight n M)

def childConnectorTip (i : Fin (childCount n M)) (a : Fin 2) : Ambient n :=
  routingPoint hn (center n M i+5*scale M) (-portCenter a*scale M) (routingDepth M)

def childConnectorTurn (i : Fin (childCount n M)) (a : Fin 2) : Ambient n :=
  routingPoint hn (center n M i+7*scale M) (-portCenter a*scale M) 0

def childConnectorEnd (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) : Ambient n :=
  routingPoint hn (center n M i+7*scale M) (connectorHeight σ i a) 0

def childConnector (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) : Set (Ambient n) :=
  closedPolyline (childConnectorTip hn i a) [childConnectorTurn hn i a,childConnectorEnd hn σ i a]

include hn hlarge in
theorem middleHeight_gt_scale : scale M < routeMiddleHeight n M := by
  have ht := (scale_small_of_large hn hlarge).1
  have hw := halfWidth_ge_four n (M : ℝ) (scale_small_of_large hn hlarge).2.2 0
  change 4 ≤ parentWidth n M 0 at hw
  unfold routeMiddleHeight
  nlinarith [mul_le_mul_of_nonneg_left hw ht.le]

include hn hlarge in
theorem connectorHeight_bounds (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) :
    scale M ≤ -portCenter a*connectorHeight σ i a ∧
    |connectorHeight σ i a| ≤ routeY n M ∧
    (childNetwork (σ i) a=1 → |connectorHeight σ i a| ≤ routeMiddleHeight n M) := by
  have ht := (scale_small_of_large hn hlarge).1
  have hH := middleHeight_gt_scale hn hlarge
  have hY := routeY_bounds hn hlarge
  have hY0 := routeY_pos hn hlarge
  have htY : scale M ≤ routeY n M := by linarith [hY.2.1]
  have hHY : routeMiddleHeight n M ≤ routeY n M := by linarith [hY.2.1]
  cases hs : σ i
  · fin_cases a
    · simpa [connectorHeight,hs,portCenter,childNetwork,abs_of_pos hY0,
        abs_of_pos hY.1] using htY
    · simpa [connectorHeight,hs,portCenter,childNetwork,abs_of_pos hY0,
        abs_of_pos hY.1] using And.intro hH.le hHY
  · fin_cases a
    · simpa [connectorHeight,hs,portCenter,childNetwork,abs_of_pos hY0,
        abs_of_pos hY.1] using And.intro hH.le hHY
    · simpa [connectorHeight,hs,portCenter,childNetwork,abs_of_pos hY0,
        abs_of_pos hY.1] using htY

theorem connectorHeight_middle (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) (ha : childNetwork (σ i) a=1) :
    connectorHeight σ i a=middleHeight σ i.val := by
  cases hs : σ i <;> fin_cases a <;>
    simp [connectorHeight,middleHeight,extendedStage_val,hs,childNetwork] at *

theorem connectorHeight_outside (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) (ha : childNetwork (σ i) a≠1) :
    connectorHeight σ i a= -portCenter a*routeY n M ∧
      childNetwork (σ i) a=rootNetwork a := by
  cases hs : σ i <;> fin_cases a <;>
    simp [connectorHeight,hs,childNetwork,rootNetwork,portCenter] at *

include hn hlarge in
theorem childConnectorTip_eq_child_tip (i : Fin (childCount n M)) (a : Fin 2) :
    childProduct hn hlarge i (entranceTip n a 5,routingDepth M/scale M)=
      childConnectorTip hn i a := by
  rw [childProduct_apply]
  apply Prod.ext
  · funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [childTangential,childConnectorTip,routingPoint,entranceTip,
        last_ne_first hn,planeRoutePoint] <;> ring
    · by_cases hl : l.val=0
      · have he : l=(⟨0,hn⟩ : Fin n) := Fin.ext hl
        subst l
        simp [childTangential,childConnectorTip,routingPoint,entranceTip,planeRoutePoint,
          routingSecond,coordSign,hn] <;> ring
      · have hl0 : l.castSucc ≠ (0 : Fin (n+1)) := by
          intro he
          exact hl (congrArg Fin.val he)
        have hl1 : l.succ ≠ routingSecond hn := by
          intro he
          have hv := congrArg Fin.val he
          simp only [Fin.val_succ,routingSecond] at hv
          omega
        simp [childTangential,childConnectorTip,routingPoint,entranceTip,planeRoutePoint,
          Fin.succ_ne_zero,hl0,Fin.castSucc_ne_last,hl1]
  · change scale M*(routingDepth M/scale M)=routingDepth M
    field_simp [ne_of_gt (scale_small_of_large hn hlarge).1]

theorem childConnectorTip_mem_entrance (i : Fin (childCount n M)) (a : Fin 2) :
    childConnectorTip hn i a ∈ childEntrance hn hlarge i a := by
  refine ⟨(entranceTip n a 5,routingDepth M/scale M),?_,childConnectorTip_eq_child_tip hn hlarge i a⟩
  exact boxPyramid_tip _ _ _ (ne_of_gt (localEntranceHeight_bounds hn hlarge).1)

theorem childConnector_compact (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) : IsCompact (childConnector hn σ i a) :=
  closedPolyline_compact _ _

theorem childConnector_connected (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) : IsConnected (childConnector hn σ i a) :=
  closedPolyline_connected _ _

theorem childConnector_contains_tip (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) :
    childConnectorTip hn i a ∈ childConnector hn σ i a := closedPolyline_start _ _

theorem childConnector_contains_end (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) :
    childConnectorEnd hn σ i a ∈ childConnector hn σ i a :=
  closedPolyline_mem_of_mem _ _ (by simp)

include hlarge in
theorem childConnector_rectangle (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) :
    childConnector hn σ i a ⊆ routingRectangle hn
      (center n M i+5*scale M) (center n M i+7*scale M)
      (min (-portCenter a*scale M) (connectorHeight σ i a))
      (max (-portCenter a*scale M) (connectorHeight σ i a)) 0 (routingDepth M) := by
  have ht := (scale_small_of_large hn hlarge).1
  have hd := (routingDepth_bounds hn hlarge).1
  apply closedPolyline_subset_convex _ (routingRectangle_convex hn _ _ _ _ _ _)
  · exact routingPoint_mem_rectangle hn ⟨le_rfl,by linarith⟩
      ⟨min_le_left _ _,le_max_left _ _⟩ ⟨hd.le,le_rfl⟩
  · intro z hz
    simp at hz
    rcases hz with rfl|rfl
    · exact routingPoint_mem_rectangle hn ⟨by linarith,le_rfl⟩
        ⟨min_le_left _ _,le_max_left _ _⟩ ⟨le_rfl,hd.le⟩
    · exact routingPoint_mem_rectangle hn ⟨by linarith,le_rfl⟩
        ⟨min_le_right _ _,le_max_right _ _⟩ ⟨le_rfl,hd.le⟩

include hlarge in
theorem childConnector_bounds (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) {z : Ambient n}
    (hz : z ∈ childConnector hn σ i a) :
    ∃ x y s, z=routingPoint hn x y s ∧
      x ∈ Icc (center n M i+5*scale M) (center n M i+7*scale M) ∧
      s ∈ Icc 0 (routingDepth M) ∧ scale M ≤ -portCenter a*y ∧
      |y| ≤ routeY n M ∧
      (childNetwork (σ i) a=1 → |y| ≤ routeMiddleHeight n M) := by
  have hrect := childConnector_rectangle hn hlarge σ i a hz
  refine ⟨z.1 0,z.1 (routingSecond hn),z.2,routingRectangle_point hn hrect,
    hrect.2.1,hrect.2.2.2,?_,?_,?_⟩
  · have hb := (connectorHeight_bounds hn hlarge σ i a).1
    have hy := hrect.2.2.1
    fin_cases a <;> norm_num [portCenter] at hb hy ⊢
    · rcases hy.2 with h|h <;> linarith
    · rcases hy.1 with h|h <;> linarith
  · have hb := (connectorHeight_bounds hn hlarge σ i a).2.1
    have ht := (scale_small_of_large hn hlarge).1
    have hH := middleHeight_gt_scale hn hlarge
    have hY := routeY_bounds hn hlarge
    have htip : |-portCenter a*scale M| ≤ routeY n M := by
      rw [abs_mul,abs_neg,portCenter_abs,one_mul,abs_of_pos ht]
      linarith [hY.2.1]
    exact abs_le.mpr
      ⟨(le_min (abs_le.mp htip).1 (abs_le.mp hb).1).trans hrect.2.2.1.1,
        hrect.2.2.1.2.trans (max_le (abs_le.mp htip).2 (abs_le.mp hb).2)⟩
  · intro ha
    have hb := (connectorHeight_bounds hn hlarge σ i a).2.2 ha
    have ht := (scale_small_of_large hn hlarge).1
    have htip : |-portCenter a*scale M| ≤ routeMiddleHeight n M := by
      rw [abs_mul,abs_neg,portCenter_abs,one_mul,abs_of_pos ht]
      exact (middleHeight_gt_scale hn hlarge).le
    exact abs_le.mpr
      ⟨(le_min (abs_le.mp htip).1 (abs_le.mp hb).1).trans hrect.2.2.1.1,
        hrect.2.2.1.2.trans (max_le (abs_le.mp htip).2 (abs_le.mp hb).2)⟩

include hn hlarge in
theorem connector_first_inside {i : Fin (childCount n M)} {x : ℝ}
    (hx : x ∈ Icc (center n M i+5*scale M) (center n M i+7*scale M)) :
    |x| < routeX n M ∧ |x-center n M i| ≤ 8*scale M := by
  have ht := (scale_small_of_large hn hlarge).1
  have hprotected : x ∈ Icc (protectedLeft n M i.val) (protectedRight n M i.val) := by
    change center n M i-9*scale M ≤ x ∧ x ≤ center n M i+9*scale M
    constructor <;> linarith [hx.1,hx.2]
  exact ⟨protected_inside_track hn hlarge i.val i.isLt hprotected,
    abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩⟩

theorem childConnector_in_frame (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) :
    childConnector hn σ i a ⊆ packetFrameProduct hn hlarge := by
  intro z hz
  obtain ⟨x,y,s,rfl,hx,hs,hsign,hy,hmiddle⟩ := childConnector_bounds hn hlarge σ i a hz
  have hfirst := connector_first_inside hn hlarge hx
  have ht := scale_small_of_large hn hlarge
  have hd := routingDepth_bounds hn hlarge
  have hs2 : |s| < 2 := by rw [abs_of_nonneg hs.1]; linarith [hs.2,hd.2.2,ht.2.1]
  apply frame_of_outer_last_small hn hlarge
    (planar_track_outer hn hlarge hfirst.1.le hy hs2) (plane_below_notch hn hlarge hy)
  intro j hj
  have hjx := hj 0
  simp only [routingPoint_first,projectedWidth,if_true,add_zero] at hjx
  by_cases he : i=j
  · subst j
    linarith [le_abs_self (x-center n M i),hx.1]
  · have hix : |x-center n M i| ≤ 9*scale M := by linarith [hfirst.2,ht.1]
    have hjx' : |x-center n M j| ≤ 9*scale M := by linarith [ht.1]
    exact he (near_center_unique hn hlarge i j x hix hjx')

include hlarge in
theorem childConnector_thin (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) {z : Ambient n}
    (hz : z ∈ childConnector hn σ i a) : |z.2| < scale M*routingSlabWidth M/4 := by
  obtain ⟨x,y,s,rfl,hx,hs,hrest⟩ := childConnector_bounds hn hlarge σ i a hz
  have hd := routingDepth_bounds hn hlarge
  have ht := (scale_small_of_large hn hlarge).1
  have hw := (routingSlabWidth_bounds hn hlarge).1
  change |s| < _
  rw [abs_of_nonneg hs.1]
  nlinarith [hs.2,mul_pos ht hw]

def fullTrack (σ : Fin (childCount n M) → Bool) (a : Fin 3) : Set (Ambient n) :=
  ![outsideTrack hn (M := M) 0,middleTrack hn σ,outsideTrack hn (M := M) 1] a

include hlarge in
theorem childConnector_end_on_assigned (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a : Fin 2) :
    childConnectorEnd hn σ i a ∈ fullTrack hn σ (childNetwork (σ i) a) := by
  have ht := (scale_small_of_large hn hlarge).1
  have hx : center n M i+7*scale M ∈
      Icc (protectedLeft n M i.val) (protectedRight n M i.val) := by
    change center n M i-9*scale M ≤ _ ∧ _ ≤ center n M i+9*scale M
    constructor <;> linarith
  by_cases ha : childNetwork (σ i) a=1
  · rw [ha]
    change routingPoint hn (center n M i+7*scale M) (connectorHeight σ i a) 0 ∈ middleTrack hn σ
    rw [connectorHeight_middle σ i a ha]
    exact middleTrack_contains_protected hn σ i hx
  · obtain ⟨hy,hnetwork⟩ := connectorHeight_outside σ i a ha
    have hxin := protected_inside_track hn hlarge i.val i.isLt hx
    rw [hnetwork]
    have he : fullTrack hn σ (rootNetwork a)=outsideTrack hn (M := M) a := by
      fin_cases a <;> rfl
    rw [he]
    exact ⟨center n M i+7*scale M,abs_le.mp hxin.le,
      by simp only [childConnectorEnd,hy]⟩

include hlarge in
theorem childConnector_projected_pairwise (σ : Fin (childCount n M) → Bool) :
    Pairwise (fun p q : Fin (childCount n M) × Fin 2 =>
      Disjoint (Prod.fst '' childConnector hn σ p.1 p.2)
        (Prod.fst '' childConnector hn σ q.1 q.2)) := by
  intro p q hpq
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,huz⟩ ⟨v,hv,hvz⟩
  obtain ⟨x,y,s,rfl,hx,hs,hsign,hy,hmid⟩ := childConnector_bounds hn hlarge σ p.1 p.2 hu
  obtain ⟨x',y',s',rfl,hx',hs',hsign',hy',hmid'⟩ := childConnector_bounds hn hlarge σ q.1 q.2 hv
  have hex := congrFun (huz.trans hvz.symm) 0
  have hey := congrFun (huz.trans hvz.symm) (routingSecond hn)
  change x=x' at hex
  change y=y' at hey
  subst x'
  subst y'
  have ht := (scale_small_of_large hn hlarge).1
  have hi := (connector_first_inside hn hlarge hx).2
  have hj := (connector_first_inside hn hlarge hx').2
  have he := near_center_unique hn hlarge p.1 q.1 x (by linarith) (by linarith)
  have hab : p.2≠q.2 := by intro hab; exact hpq (Prod.ext he hab)
  rcases p with ⟨i,a⟩
  rcases q with ⟨j,b⟩
  fin_cases a <;> fin_cases b <;> norm_num [portCenter] at * <;> linarith

/-- Sharper entrance coordinates are needed to compare the complete
closed pyramid with the new connector carriers. -/
theorem childEntrance_routing_coordinates (i : Fin (childCount n M)) (a : Fin 2)
    {z : Ambient n} (hz : z ∈ childEntrance hn hlarge i a) :
    z.1 0 ∈ Icc (center n M i+3*scale M) (center n M i+5*scale M) ∧
    |z.1 (routingSecond hn)+portCenter a*scale M| ≤ scale M/8 := by
  obtain ⟨u,hu,rfl⟩ := hz
  have ht := (scale_small_of_large hn hlarge).1
  have hlast := boxPyramid_coordinate_bounds _ _ _ _ hu (Fin.last n)
  have hl : 3 ≤ u.1 (Fin.last n) ∧ u.1 (Fin.last n) ≤ 5 := by
    simp [portLower,portUpper,entranceTip,last_ne_first hn] at hlast
    rcases hlast with ⟨h|h,h'|h'⟩ <;> constructor <;> linarith
  have hfirst := portPyramid_first a 5 (routingDepth M/scale M) hu
  constructor
  · rw [childProduct_apply]
    change center n M i+3*scale M ≤ center n M i+scale M*u.1 (Fin.last n) ∧
      center n M i+scale M*u.1 (Fin.last n) ≤ center n M i+5*scale M
    constructor <;> nlinarith [hl.1,hl.2]
  · rw [childProduct_second]
    exact abs_le.mpr ⟨by nlinarith [hfirst.2],by nlinarith [hfirst.1]⟩

theorem childEntrance_second_bounds (i : Fin (childCount n M)) (a : Fin 2)
    {z : Ambient n} (hz : z ∈ childEntrance hn hlarge i a) :
    7*scale M/8 ≤ -portCenter a*z.1 (routingSecond hn) ∧
      |z.1 (routingSecond hn)| ≤ 9*scale M/8 := by
  have h := (childEntrance_routing_coordinates hn hlarge i a hz).2
  have ht := (scale_small_of_large hn hlarge).1
  have hab := abs_add_le (z.1 (routingSecond hn)+portCenter a*scale M) (-portCenter a*scale M)
  have he : |portCenter a*scale M|=scale M := by
    rw [abs_mul,portCenter_abs,one_mul,abs_of_pos ht]
  have hab' : |z.1 (routingSecond hn)| ≤ scale M/8+scale M := by
    have he' : z.1 (routingSecond hn)+portCenter a*scale M+-portCenter a*scale M=
        z.1 (routingSecond hn) := by ring
    rw [he',abs_mul,abs_neg,portCenter_abs,one_mul,abs_of_pos ht] at hab
    linarith
  refine ⟨?_,by linarith⟩
  have hb := abs_le.mp h
  fin_cases a <;> norm_num [portCenter] at * <;> linarith

theorem childConnector_wrong_entrance_disjoint (σ : Fin (childCount n M) → Bool)
    (i j : Fin (childCount n M)) (a b : Fin 2) (hne : (i,a)≠(j,b)) :
    Disjoint (Prod.fst '' childConnector hn σ i a) (Prod.fst '' childEntrance hn hlarge j b) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,huz⟩ ⟨v,hv,hvz⟩
  obtain ⟨x,y,s,rfl,hx,hs,hsign,hy,hmid⟩ := childConnector_bounds hn hlarge σ i a hu
  have he := huz.trans hvz.symm
  have hex := congrFun he 0
  have hey := congrFun he (routingSecond hn)
  change x=v.1 0 at hex
  change y=v.1 (routingSecond hn) at hey
  have hvcoord := childEntrance_routing_coordinates hn hlarge j b hv
  have hvsign := (childEntrance_second_bounds hn hlarge j b hv).1
  have ht := (scale_small_of_large hn hlarge).1
  have hjx : |x-center n M j| ≤ 9*scale M := by
    rw [hex]
    exact abs_le.mpr ⟨by linarith [hvcoord.1.1],by linarith [hvcoord.1.2]⟩
  have hix := (connector_first_inside hn hlarge hx).2
  have hij := near_center_unique hn hlarge i j x (by linarith) hjx
  have hab : a≠b := by intro hab; exact hne (Prod.ext hij hab)
  rw [← hey] at hvsign
  fin_cases a <;> fin_cases b <;> norm_num [portCenter] at * <;> linarith

include hlarge in
theorem childConnector_root_entrance_disjoint (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) (a b : Fin 2) :
    Disjoint (Prod.fst '' childConnector hn σ i a) (Prod.fst '' rootEntrance n M b) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,huz⟩ ⟨v,hv,hvz⟩
  obtain ⟨x,y,s,rfl,hx,hs,hsign,hy,hmid⟩ := childConnector_bounds hn hlarge σ i a hu
  have he := congrFun (huz.trans hvz.symm) (Fin.last n)
  have hvlast := (rootEntrance_last hn b hv).1
  change planeRoutePoint hn x y (Fin.last n)=v.1 (Fin.last n) at he
  rw [planeRoutePoint_last] at he
  split_ifs at he with hn1
  · have hY := routeY_planar_small hn hlarge hn1
    linarith [le_abs_self y]
  · linarith

end RitzPk.PacketPacking
