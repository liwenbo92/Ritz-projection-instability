import RitzPk.Completion.HighDim.PacketRootRoutes

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open RitzPk.Completion.HighDim.PacketParameters (portCenter)
open Set RitzMain.Analysis.Sobolev
open RitzPk.Completion.HighDim
open scoped Topology Classical

variable {n M : ℕ} (hn : 0 < n) (hlarge : 100*100^n < M)

def routingPoint (x y s : ℝ) : Ambient n := (planeRoutePoint hn x y,s)

@[simp] theorem routingPoint_first (x y s : ℝ) :
    (routingPoint hn x y s).1 0=x := planeRoutePoint_first hn x y

@[simp] theorem routingPoint_second (x y s : ℝ) :
    (routingPoint hn x y s).1 (routingSecond hn)=y := by
  simp [routingPoint,planeRoutePoint,routingSecond_ne_first hn]

@[simp] theorem routingPoint_normal (x y s : ℝ) :
    (routingPoint hn x y s).2=s := rfl

theorem routingPoint_mix (x y s x' y' s' a b : ℝ) :
    a • routingPoint hn x y s+b • routingPoint hn x' y' s'=
      routingPoint hn (a*x+b*x') (a*y+b*y') (a*s+b*s') := by
  apply Prod.ext
  · funext j
    simp only [routingPoint,Prod.fst_add,Prod.smul_fst,planeRoutePoint,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring
  · rfl

def horizontalRoute (L R y : ℝ) : Set (Ambient n) :=
  (fun x => routingPoint hn x y 0) '' Icc L R

def verticalRoute (x a b : ℝ) : Set (Ambient n) :=
  (fun y => routingPoint hn x y 0) '' Icc (min a b) (max a b)

theorem routingPoint_continuous {α : Type*} [TopologicalSpace α] {x y s : α → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hs : Continuous s) :
    Continuous (fun t => routingPoint hn (x t) (y t) (s t)) := by
  unfold routingPoint
  refine Continuous.prodMk ?_ hs
  apply continuous_pi
  intro j
  by_cases h0 : j = 0
  · simp only [planeRoutePoint,if_pos h0]
    exact hx
  · by_cases h1 : j = routingSecond hn
    · simp only [planeRoutePoint,if_neg h0,if_pos h1]
      exact hy
    · simp only [planeRoutePoint,if_neg h0,if_neg h1]
      exact continuous_const

theorem horizontalRoute_compact (L R y : ℝ) : IsCompact (horizontalRoute hn L R y) :=
  isCompact_Icc.image (routingPoint_continuous hn continuous_id continuous_const continuous_const)

theorem verticalRoute_compact (x a b : ℝ) : IsCompact (verticalRoute hn x a b) :=
  isCompact_Icc.image (routingPoint_continuous hn continuous_const continuous_id continuous_const)

theorem horizontalRoute_connected (L R y : ℝ) (hLR : L ≤ R) :
    IsConnected (horizontalRoute hn L R y) :=
  (show IsConnected (Icc L R) from
    ⟨⟨L,le_rfl,hLR⟩,(convex_Icc L R).isPreconnected⟩).image
      (fun x => routingPoint hn x y 0) (routingPoint_continuous hn continuous_id continuous_const continuous_const).continuousOn

theorem verticalRoute_connected (x a b : ℝ) : IsConnected (verticalRoute hn x a b) :=
  (show IsConnected (Icc (min a b) (max a b)) from
    ⟨⟨a,min_le_left _ _,le_max_left _ _⟩,(convex_Icc _ _).isPreconnected⟩).image
      (fun y => routingPoint hn x y 0) (routingPoint_continuous hn continuous_const continuous_id continuous_const).continuousOn

theorem horizontalRoute_left (L R y : ℝ) (hLR : L ≤ R) :
    routingPoint hn L y 0 ∈ horizontalRoute hn L R y := ⟨L,⟨le_rfl,hLR⟩,rfl⟩

theorem horizontalRoute_right (L R y : ℝ) (hLR : L ≤ R) :
    routingPoint hn R y 0 ∈ horizontalRoute hn L R y := ⟨R,⟨hLR,le_rfl⟩,rfl⟩

theorem verticalRoute_left (x a b : ℝ) : routingPoint hn x a 0 ∈ verticalRoute hn x a b :=
  ⟨a,⟨min_le_left _ _,le_max_left _ _⟩,rfl⟩

theorem verticalRoute_right (x a b : ℝ) : routingPoint hn x b 0 ∈ verticalRoute hn x a b :=
  ⟨b,⟨min_le_right _ _,le_max_right _ _⟩,rfl⟩

/-- Extend the literal row formulas to natural indices only to express
the finite adjacent-chain proof.  The final union uses admitted indices. -/
def routeCenter (n M j : ℕ) : ℝ :=
  40*scale M*((j:ℝ)-((childCount n M:ℝ)-1)/2)

@[simp] theorem routeCenter_val (i : Fin (childCount n M)) :
    routeCenter n M i.val=center n M i := rfl

theorem routeCenter_succ (j : ℕ) :
    routeCenter n M (j+1)=routeCenter n M j+40*scale M := by
  unfold routeCenter
  push_cast
  ring

include hn hlarge in
theorem routeCenter_mono {i j : ℕ} (hij : i ≤ j) : routeCenter n M i ≤ routeCenter n M j := by
  have ht := (scale_small_of_large hn hlarge).1
  have hij' : (i:ℝ) ≤ j := by exact_mod_cast hij
  unfold routeCenter
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right hij' _) (by positivity)

def extendedStage (σ : Fin (childCount n M) → Bool) (j : ℕ) : Bool :=
  if hj : j < childCount n M then σ ⟨j,hj⟩ else false

@[simp] theorem extendedStage_val (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) : extendedStage σ i.val=σ i := by
  simp [extendedStage,i.isLt]

def middleHeight (σ : Fin (childCount n M) → Bool) (j : ℕ) : ℝ :=
  if extendedStage σ j then -routeMiddleHeight n M else routeMiddleHeight n M

include hn hlarge in
theorem middleHeight_abs (σ : Fin (childCount n M) → Bool) (j : ℕ) :
    |middleHeight σ j|=routeMiddleHeight n M := by
  have h := (routeY_bounds hn hlarge).1
  unfold middleHeight
  split_ifs <;> simp [abs_of_pos h]

def protectedLeft (n M j : ℕ) : ℝ := routeCenter n M j-9*scale M
def protectedRight (n M j : ℕ) : ℝ := routeCenter n M j+9*scale M

include hn hlarge in
theorem protected_order (j : ℕ) : protectedLeft n M j ≤ protectedRight n M j := by
  have ht := (scale_small_of_large hn hlarge).1
  dsimp [protectedLeft,protectedRight]
  linarith

theorem protected_gap (j : ℕ) :
    protectedLeft n M (j+1)-protectedRight n M j=22*scale M := by
  rw [protectedLeft,protectedRight,routeCenter_succ]
  ring

include hn hlarge in
theorem protected_gap_order (j : ℕ) : protectedRight n M j ≤ protectedLeft n M (j+1) := by
  have ht := (scale_small_of_large hn hlarge).1
  linarith [protected_gap (n := n) (M := M) j]

def protectedTrack (σ : Fin (childCount n M) → Bool) (j : ℕ) : Set (Ambient n) :=
  horizontalRoute hn (protectedLeft n M j) (protectedRight n M j) (middleHeight σ j)

def middleGap (σ : Fin (childCount n M) → Bool) (j : ℕ) : Set (Ambient n) :=
  (verticalRoute hn (protectedRight n M j) (middleHeight σ j) 0 ∪
    horizontalRoute hn (protectedRight n M j) (protectedLeft n M (j+1)) 0) ∪
      verticalRoute hn (protectedLeft n M (j+1)) 0 (middleHeight σ (j+1))

def middlePiece (σ : Fin (childCount n M) → Bool) (j : ℕ) : Set (Ambient n) :=
  protectedTrack hn σ j ∪ if j+1 < childCount n M then middleGap hn σ j else ∅

def middleTrack (σ : Fin (childCount n M) → Bool) : Set (Ambient n) :=
  ⋃ i : Fin (childCount n M), middlePiece hn σ i.val

def outsideTrack (a : Fin 2) : Set (Ambient n) :=
  horizontalRoute hn (-routeX n M) (routeX n M) (-portCenter a*routeY n M)

theorem middleGap_compact (σ : Fin (childCount n M) → Bool) (j : ℕ) :
    IsCompact (middleGap hn σ j) :=
  ((verticalRoute_compact hn _ _ _).union (horizontalRoute_compact hn _ _ _)).union
    (verticalRoute_compact hn _ _ _)

include hlarge in
theorem middleGap_connected (σ : Fin (childCount n M) → Bool) (j : ℕ) :
    IsConnected (middleGap hn σ j) := by
  have hj := protected_gap_order hn hlarge j
  have h1 : IsConnected (verticalRoute hn (protectedRight n M j) (middleHeight σ j) 0 ∪
      horizontalRoute hn (protectedRight n M j) (protectedLeft n M (j+1)) 0) := IsConnected.union
    ⟨routingPoint hn (protectedRight n M j) 0 0,
      verticalRoute_right hn _ _ _,horizontalRoute_left hn _ _ _ hj⟩
    (verticalRoute_connected hn _ _ _) (horizontalRoute_connected hn _ _ _ hj)
  exact IsConnected.union
    ⟨routingPoint hn (protectedLeft n M (j+1)) 0 0,
      Or.inr (horizontalRoute_right hn _ _ _ hj),verticalRoute_left hn _ _ _⟩
    h1 (verticalRoute_connected hn _ _ _)

theorem middlePiece_compact (σ : Fin (childCount n M) → Bool) (j : ℕ) :
    IsCompact (middlePiece hn σ j) := by
  unfold middlePiece
  split_ifs
  · exact (horizontalRoute_compact hn _ _ _).union (middleGap_compact hn σ j)
  · simpa only [union_empty,protectedTrack] using horizontalRoute_compact hn
      (protectedLeft n M j) (protectedRight n M j) (middleHeight σ j)

include hlarge in
theorem middlePiece_connected (σ : Fin (childCount n M) → Bool) (j : ℕ) :
    IsConnected (middlePiece hn σ j) := by
  have hc := horizontalRoute_connected hn (protectedLeft n M j)
    (protectedRight n M j) (middleHeight σ j) (protected_order hn hlarge j)
  unfold middlePiece
  split_ifs
  · exact IsConnected.union
      ⟨routingPoint hn (protectedRight n M j) (middleHeight σ j) 0,
        horizontalRoute_right hn _ _ _ (protected_order hn hlarge j),
        Or.inl (Or.inl (verticalRoute_left hn _ _ _))⟩
      hc (middleGap_connected hn hlarge σ j)
  · simpa only [union_empty,protectedTrack] using hc

include hlarge in
theorem middlePiece_left (σ : Fin (childCount n M) → Bool) (j : ℕ) :
    routingPoint hn (protectedLeft n M j) (middleHeight σ j) 0 ∈ middlePiece hn σ j :=
  Or.inl (horizontalRoute_left hn _ _ _ (protected_order hn hlarge j))

theorem middlePiece_next (σ : Fin (childCount n M) → Bool) (j : ℕ)
    (hj : j+1 < childCount n M) :
    routingPoint hn (protectedLeft n M (j+1)) (middleHeight σ (j+1)) 0 ∈ middlePiece hn σ j := by
  apply Or.inr
  rw [if_pos hj]
  exact Or.inr (verticalRoute_right hn _ _ _)

theorem middleTrack_eq_natUnion (σ : Fin (childCount n M) → Bool) :
    middleTrack hn σ=⋃ j ∈ Iio (childCount n M), middlePiece hn σ j := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i.val,mem_iUnion.mpr ⟨i.isLt,hi⟩⟩
  · intro hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨hj,hx⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩

theorem middleTrack_compact (σ : Fin (childCount n M) → Bool) :
    IsCompact (middleTrack hn σ) := isCompact_iUnion (fun i => middlePiece_compact hn σ i.val)

include hlarge in
theorem middleTrack_connected (σ : Fin (childCount n M) → Bool) :
    IsConnected (middleTrack hn σ) := by
  have hN : 0 < childCount n M := by
    have hM : 0 < M := by omega
    unfold childCount
    exact Nat.mul_pos (by norm_num) (pow_pos hM _)
  rw [middleTrack_eq_natUnion]
  apply IsConnected.biUnion_of_chain ⟨0,hN⟩ ordConnected_Iio
  · intro j hj
    exact middlePiece_connected hn hlarge σ j
  · intro j hj hj'
    change j+1 < childCount n M at hj'
    exact ⟨routingPoint hn (protectedLeft n M (j+1)) (middleHeight σ (j+1)) 0,
      middlePiece_next hn σ j hj',middlePiece_left hn hlarge σ (j+1)⟩

theorem outsideTrack_compact (a : Fin 2) : IsCompact (outsideTrack hn (M := M) a) :=
  horizontalRoute_compact hn _ _ _

include hlarge in
theorem outsideTrack_connected (a : Fin 2) : IsConnected (outsideTrack hn (M := M) a) :=
  horizontalRoute_connected hn _ _ _ (by have := routeX_gt_one hn hlarge; linarith)

/-- A planar carrier certificate.  The protected radius eight is
strictly inside the radius-nine middle plateaux and contains every
entrance and every offset-five-to-seven connector. -/
def MiddleSafe (_hn : 0 < n) (σ : Fin (childCount n M) → Bool) (x y : ℝ) : Prop :=
  |x| < routeX n M ∧ |y| ≤ routeMiddleHeight n M ∧
    ∀ i : Fin (childCount n M), |x-center n M i| ≤ 8*scale M → y=middleHeight σ i.val

include hn hlarge in
theorem near_center_unique (i j : Fin (childCount n M)) (x : ℝ)
    (hi : |x-center n M i| ≤ 9*scale M) (hj : |x-center n M j| ≤ 9*scale M) : i=j := by
  by_contra hij
  have hs := center_sep (show 0<M by omega) hij
  have ht := (scale_small_of_large hn hlarge).1
  have hab : |center n M i-center n M j| ≤
      |x-center n M i|+|x-center n M j| := by
    calc
      _ = |(center n M i-x)+(x-center n M j)| := by congr 1; ring
      _ ≤ |center n M i-x|+|x-center n M j| := abs_add_le _ _
      _ = _ := by rw [abs_sub_comm]
  linarith

include hn hlarge in
theorem protected_inside_track (j : ℕ) (hj : j < childCount n M) {x : ℝ}
    (hx : x ∈ Icc (protectedLeft n M j) (protectedRight n M j)) : |x| < routeX n M := by
  let i : Fin (childCount n M) := ⟨j,hj⟩
  have hc := center_margin hn hlarge i
  have ht := (scale_small_of_large hn hlarge).1
  have hx' : |x-center n M i| ≤ 9*scale M := by
    change routeCenter n M j-9*scale M ≤ x ∧ x ≤ routeCenter n M j+9*scale M at hx
    change |x-routeCenter n M j| ≤ 9*scale M
    exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hab := abs_add_le (x-center n M i) (center n M i)
  rw [sub_add_cancel] at hab
  change |center n M i|+10*scale M < parentWidth n M 0/2 at hc
  unfold routeX
  linarith

include hlarge in
theorem protected_safe (σ : Fin (childCount n M) → Bool) (j : ℕ)
    (hj : j < childCount n M) {x : ℝ}
    (hx : x ∈ Icc (protectedLeft n M j) (protectedRight n M j)) :
    MiddleSafe hn σ x (middleHeight σ j) := by
  refine ⟨protected_inside_track hn hlarge j hj hx,(middleHeight_abs hn hlarge σ j).le,?_⟩
  intro i hi
  let j' : Fin (childCount n M) := ⟨j,hj⟩
  have hjx : |x-center n M j'| ≤ 9*scale M := by
    apply abs_le.mpr
    change routeCenter n M j-9*scale M ≤ x ∧ x ≤ routeCenter n M j+9*scale M at hx
    change -(9*scale M) ≤ x-routeCenter n M j ∧ x-routeCenter n M j ≤ 9*scale M
    constructor <;> linarith [hx.1,hx.2]
  have hix : |x-center n M i| ≤ 9*scale M := by
    have ht := (scale_small_of_large hn hlarge).1
    linarith
  have he := near_center_unique hn hlarge j' i x hjx hix
  exact congrArg (fun a : Fin (childCount n M) => middleHeight σ a.val) he

include hn hlarge in
theorem gap_far_from_centers (j : ℕ) {x : ℝ}
    (hx : x ∈ Icc (protectedRight n M j) (protectedLeft n M (j+1)))
    (i : Fin (childCount n M)) : 8*scale M < |x-center n M i| := by
  have ht := (scale_small_of_large hn hlarge).1
  by_cases hij : i.val ≤ j
  · have hc := routeCenter_mono hn hlarge hij
    change center n M i ≤ routeCenter n M j at hc
    change routeCenter n M j+9*scale M ≤ x ∧ _ at hx
    have hp : 0 ≤ x-center n M i := by linarith [hx.1]
    rw [abs_of_nonneg hp]
    linarith [hx.1]
  · have hc := routeCenter_mono hn hlarge (show j+1 ≤ i.val by omega)
    change routeCenter n M (j+1) ≤ center n M i at hc
    change _ ∧ x ≤ routeCenter n M (j+1)-9*scale M at hx
    have hp : x-center n M i ≤ 0 := by linarith [hx.2]
    rw [abs_of_nonpos hp]
    linarith [hx.2]

include hlarge in
theorem gap_safe (σ : Fin (childCount n M) → Bool) (j : ℕ)
    (hj : j+1 < childCount n M) {x y : ℝ}
    (hx : x ∈ Icc (protectedRight n M j) (protectedLeft n M (j+1)))
    (hy : |y| ≤ routeMiddleHeight n M) : MiddleSafe hn σ x y := by
  have hlo := protected_inside_track hn hlarge j (by omega)
    (show protectedRight n M j ∈ Icc (protectedLeft n M j) (protectedRight n M j) from
      ⟨protected_order hn hlarge j,le_rfl⟩)
  have hhi := protected_inside_track hn hlarge (j+1) hj
    (show protectedLeft n M (j+1) ∈ Icc (protectedLeft n M (j+1)) (protectedRight n M (j+1)) from
      ⟨le_rfl,protected_order hn hlarge (j+1)⟩)
  refine ⟨abs_lt.mpr ⟨(abs_lt.mp hlo).1.trans_le hx.1,hx.2.trans_lt (abs_lt.mp hhi).2⟩,hy,?_⟩
  intro i hi
  exact False.elim ((not_le_of_gt (gap_far_from_centers hn hlarge j hx i)) hi)

include hlarge in
theorem middleTrack_safe (σ : Fin (childCount n M) → Bool) {z : Ambient n}
    (hz : z ∈ middleTrack hn σ) :
    ∃ x y, z=routingPoint hn x y 0 ∧ MiddleSafe hn σ x y := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  rcases hi with hp|hg
  · obtain ⟨x,hx,rfl⟩ := hp
    exact ⟨x,middleHeight σ i.val,rfl,protected_safe hn hlarge σ i.val i.isLt hx⟩
  · by_cases hnxt : i.val+1 < childCount n M
    · rw [if_pos hnxt] at hg
      rcases hg with (hv|hh)|hv
      · obtain ⟨y,hy,rfl⟩ := hv
        refine ⟨protectedRight n M i.val,y,rfl,?_⟩
        apply gap_safe hn hlarge σ i.val hnxt
          ⟨le_rfl,protected_gap_order hn hlarge i.val⟩
        have hb := middleHeight_abs hn hlarge σ i.val
        have hH := (routeY_bounds hn hlarge).1
        apply abs_le.mpr
        constructor
        · exact (le_min (abs_le.mp hb.le).1 (by linarith)).trans hy.1
        · exact hy.2.trans (max_le (abs_le.mp hb.le).2 (by linarith))
      · obtain ⟨x,hx,rfl⟩ := hh
        exact ⟨x,0,rfl,gap_safe hn hlarge σ i.val hnxt hx
          (by rw [abs_zero]; exact (routeY_bounds hn hlarge).1.le)⟩
      · obtain ⟨y,hy,rfl⟩ := hv
        refine ⟨protectedLeft n M (i.val+1),y,rfl,?_⟩
        apply gap_safe hn hlarge σ i.val hnxt
          ⟨protected_gap_order hn hlarge i.val,le_rfl⟩
        have hb := middleHeight_abs hn hlarge σ (i.val+1)
        have hH := (routeY_bounds hn hlarge).1
        apply abs_le.mpr
        constructor
        · exact (le_min (by linarith) (abs_le.mp hb.le).1).trans hy.1
        · exact hy.2.trans (max_le (by linarith) (abs_le.mp hb.le).2)
    · rw [if_neg hnxt] at hg
      exact False.elim hg

include hlarge in
theorem plane_below_notch {x y : ℝ} (hy : |y| ≤ routeY n M) :
    planeRoutePoint hn x y (Fin.last n) < 2 := by
  rw [planeRoutePoint_last]
  split_ifs with he
  · have hb := routeY_planar_small hn hlarge he
    linarith [le_abs_self y]
  · norm_num

include hn hlarge in
theorem routeY_pos : 0 < routeY n M := by
  have h := routeY_bounds hn hlarge
  have ht := (scale_small_of_large hn hlarge).1
  linarith [h.1,h.2.1]

include hlarge in
theorem planar_track_outer {x y s : ℝ} (hx : |x| ≤ routeX n M)
    (hy : |y| ≤ routeY n M) (hs : |s| < 2) : routingPoint hn x y s ∈ outerBox n M := by
  apply planeRoutePoint_in_outer hn hlarge
  · exact hx.trans_lt (by have := rootRoute_width_margin hn hlarge; linarith)
  · have hb := (routeY_bounds hn hlarge).2.2
    have hw := halfWidth_ge_four n (M : ℝ) (scale_small_of_large hn hlarge).2.2 (routingSecond hn)
    change 4 ≤ parentWidth n M (routingSecond hn) at hw
    linarith
  · exact hs

include hlarge in
theorem projectedWidth_second :
    projectedWidth n M (routingSecond hn)=scale M*parentWidth n M 0 := by
  rw [projectedWidth,if_neg (routingSecond_ne_first hn)]
  exact (halfWidth_succ n (M : ℝ) (by exact_mod_cast (show 0<M by omega))
    (⟨0,hn⟩ : Fin n)).symm

theorem middleTrack_in_frame (σ : Fin (childCount n M) → Bool) :
    middleTrack hn σ ⊆ packetFrameProduct hn hlarge := by
  intro z hz
  obtain ⟨x,y,rfl,hx,hy,hprotect⟩ := middleTrack_safe hn hlarge σ hz
  have hY := routeY_bounds hn hlarge
  have ht := (scale_small_of_large hn hlarge).1
  have hyY : |y| ≤ routeY n M := by linarith [hY.2.1]
  apply frame_of_outer_last_small hn hlarge
    (planar_track_outer hn hlarge hx.le hyY (by norm_num))
    (plane_below_notch hn hlarge hyY)
  intro i hi
  have hfirst := hi 0
  have hsecond := hi (routingSecond hn)
  simp only [routingPoint_first,projectedWidth,if_true,add_zero] at hfirst
  have he := hprotect i (by linarith)
  have hab := middleHeight_abs hn hlarge σ i.val
  rw [routingPoint_second,
    if_neg (routingSecond_ne_first hn),sub_zero,add_zero,projectedWidth_second hn hlarge] at hsecond
  rw [he,hab] at hsecond
  unfold routeMiddleHeight at hsecond
  linarith

theorem outsideTrack_in_frame (a : Fin 2) :
    outsideTrack hn (M := M) a ⊆ packetFrameProduct hn hlarge := by
  rintro z ⟨x,hx,rfl⟩
  have hY := routeY_pos hn hlarge
  have he : |-portCenter a*routeY n M|=routeY n M := by
    rw [abs_mul,abs_neg,portCenter_abs,one_mul,abs_of_pos hY]
  apply frame_of_outer_last_small hn hlarge
    (planar_track_outer hn hlarge (abs_le.mpr hx) he.le (by norm_num))
    (plane_below_notch hn hlarge he.le)
  intro i hi
  have hsecond := hi (routingSecond hn)
  rw [routingPoint_second,
    if_neg (routingSecond_ne_first hn),sub_zero,add_zero,projectedWidth_second hn hlarge,he] at hsecond
  have ht := (scale_small_of_large hn hlarge).1
  unfold routeY at hsecond
  linarith

theorem middleTrack_contains_protected (σ : Fin (childCount n M) → Bool)
    (i : Fin (childCount n M)) {x : ℝ}
    (hx : x ∈ Icc (protectedLeft n M i.val) (protectedRight n M i.val)) :
    routingPoint hn x (middleHeight σ i.val) 0 ∈ middleTrack hn σ :=
  mem_iUnion.mpr ⟨i,Or.inl ⟨x,hx,rfl⟩⟩

include hlarge in
theorem outsideTrack_contains_rootStart (a : Fin 2) :
    rootRouteStart hn (M := M) a ∈ outsideTrack hn (M := M) a := by
  refine ⟨portCenter a*routeX n M,?_,rfl⟩
  have hX := routeX_gt_one hn hlarge
  apply abs_le.mp
  exact (show |portCenter a*routeX n M|=routeX n M by
    rw [abs_mul,portCenter_abs,one_mul,abs_of_pos (by linarith : 0<routeX n M)]).le

include hlarge in
theorem outsideTracks_projected_disjoint : Pairwise (fun a b : Fin 2 =>
    Disjoint (Prod.fst '' outsideTrack hn (M := M) a) (Prod.fst '' outsideTrack hn (M := M) b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro z ⟨_,⟨x,hx,rfl⟩,hxz⟩ ⟨_,⟨y,hy,rfl⟩,hyz⟩
  have he := congrFun (hxz.trans hyz.symm) (routingSecond hn)
  change -portCenter a*routeY n M= -portCenter b*routeY n M at he
  have hY := routeY_pos hn hlarge
  fin_cases a <;> fin_cases b <;> norm_num [portCenter] at * <;> linarith

include hlarge in
theorem middle_outside_projected_disjoint (σ : Fin (childCount n M) → Bool) (a : Fin 2) :
    Disjoint (Prod.fst '' middleTrack hn σ) (Prod.fst '' outsideTrack hn (M := M) a) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨u,hu,huz⟩ ⟨_,⟨x,hx,rfl⟩,hxz⟩
  obtain ⟨v,y,rfl,hv,hy,hprotect⟩ := middleTrack_safe hn hlarge σ hu
  have he := congrFun (huz.trans hxz.symm) (routingSecond hn)
  change y= -portCenter a*routeY n M at he
  have hY := routeY_pos hn hlarge
  rw [he,abs_mul,abs_neg,portCenter_abs,one_mul,abs_of_pos hY] at hy
  have hb := routeY_bounds hn hlarge
  have ht := (scale_small_of_large hn hlarge).1
  linarith [hb.2.1]

end RitzPk.PacketPacking
