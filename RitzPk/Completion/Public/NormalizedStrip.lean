import RitzPk.Completion.Public.FlowGraph
import RitzPk.Completion.Geometry.HeightApproximationData

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzPk.Completion.Geometry Set Metric
open scoped NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {P : FixedFlowHeight Ω}
  {u : E d → ℝ} {L : ℝ≥0}

def normalizedCylinder (P : FixedFlowHeight Ω) : Set (E d × ℝ) :=
  frontier (P.proxy : Set (E d)) ×ˢ Icc (0 : ℝ) 1

def normalizedFlow (P : FixedFlowHeight Ω) (u : E d → ℝ) (x : E d × ℝ) : E d :=
  P.flow (x.1,x.2 * u x.1)

def timeFactor (P : FixedFlowHeight Ω) (L : ℝ≥0) : ℝ :=
  max 1 (max (P.upper + (L : ℝ)) ((1 + (L : ℝ))/(P.lower/2)))

def normalizedConstant (P : FixedFlowHeight Ω) (L : ℝ≥0) : ℝ :=
  P.timeFactor L * P.metricConstant

theorem normalizedConstant_pos (P : FixedFlowHeight Ω) (L : ℝ≥0) :
    0 < P.normalizedConstant L :=
  mul_pos (zero_lt_one.trans_le (le_max_left _ _)) P.metricConstant_pos

theorem normalized_zero (P : FixedFlowHeight Ω) (u : E d → ℝ)
    (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
    P.normalizedFlow u (p,0) = p := by
  change P.flow (p,0 * u p) = p
  rw [zero_mul,P.initial p hp]

theorem normalized_one (P : FixedFlowHeight Ω) (u : E d → ℝ) (p : E d) :
    P.normalizedFlow u (p,1) = P.cap u p := by
  change P.flow (p,1 * u p) = P.flow (p,u p)
  rw [one_mul]

/-- A height in the available tube. Unlike a shortened cap, this may
pass above the given graph. The purely metric arguments use only
the range and the Lipschitz constant. -/
structure TubeHeight (P : FixedFlowHeight Ω) (u : E d → ℝ) (L : ℝ≥0) : Prop where
  lip : LipschitzOnWith L u (frontier (P.proxy : Set (E d)))
  range : ∀ p ∈ frontier (P.proxy : Set (E d)), P.lower/2 ≤ u p ∧ u p ≤ P.upper

namespace TubeHeight
variable (H : TubeHeight P u L)
include H

theorem pos (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) : 0 < u p :=
  (half_pos P.lower_pos).trans_le (H.range p hp).1

theorem normalized_times {x : E d × ℝ} (hx : x ∈ P.normalizedCylinder) :
    0 ≤ x.2 * u x.1 ∧ x.2 * u x.1 ≤ u x.1 := by
  have hu := (H.pos _ hx.1).le
  exact ⟨mul_nonneg hx.2.1 hu,
    (mul_le_mul_of_nonneg_right hx.2.2 hu).trans_eq (one_mul _)⟩

theorem normalized_image :
    P.normalizedFlow u '' P.normalizedCylinder = P.closedStrip u := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨(x.1,x.2 * u x.1),⟨hx.1,H.normalized_times hx⟩,rfl⟩
  · rintro _ ⟨⟨p,t⟩,⟨hp,ht,htu⟩,rfl⟩
    have hu := H.pos p hp
    refine ⟨(p,t / u p),⟨hp,div_nonneg ht hu.le,(div_le_one hu).mpr htu⟩,?_⟩
    change P.flow (p,t / u p * u p) = P.flow (p,t)
    rw [div_mul_cancel₀ _ hu.ne']

/-- Moving the second base point while keeping the second normalized
time fixed costs at most L times the base point distance. Apply that
estimate in both directions. -/
theorem normalized_time_bounds (x : E d × ℝ) (hx : x ∈ P.normalizedCylinder)
    (y : E d × ℝ) (hy : y ∈ P.normalizedCylinder) :
    dist (x.2 * u x.1) (y.2 * u y.1) ≤ P.upper * dist x.2 y.2 + (L:ℝ) * dist x.1 y.1 ∧
    dist x.2 y.2 * (P.lower/2) ≤ dist (x.2 * u x.1) (y.2 * u y.1) +
      (L:ℝ) * dist x.1 y.1 := by
  have hshift : dist (y.2 * u x.1) (y.2 * u y.1) ≤ (L:ℝ) * dist x.1 y.1 := by
    rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg hy.2.1,← Real.dist_eq]
    calc
      _ ≤ 1 * dist (u x.1) (u y.1) := mul_le_mul_of_nonneg_right hy.2.2 dist_nonneg
      _ = dist (u x.1) (u y.1) := one_mul _
      _ ≤ _ := H.lip.dist_le_mul x.1 hx.1 y.1 hy.1
  have he : dist (x.2 * u x.1) (y.2 * u x.1) = dist x.2 y.2 * u x.1 := by
    rw [Real.dist_eq,← sub_mul,abs_mul,abs_of_pos (H.pos x.1 hx.1),Real.dist_eq]
  constructor
  · refine (dist_triangle _ (y.2 * u x.1) _).trans (add_le_add ?_ hshift)
    rw [he,mul_comm P.upper]
    exact mul_le_mul_of_nonneg_left (H.range _ hx.1).2 dist_nonneg
  · calc
      _ ≤ dist x.2 y.2 * u x.1 :=
        mul_le_mul_of_nonneg_left (H.range _ hx.1).1 dist_nonneg
      _ = dist (x.2 * u x.1) (y.2 * u x.1) := he.symm
      _ ≤ dist (x.2 * u x.1) (y.2 * u y.1) + dist (y.2 * u y.1) (y.2 * u x.1) :=
        dist_triangle _ _ _
      _ ≤ _ := add_le_add le_rfl ((dist_comm _ _).le.trans hshift)

/-- The normalized chart and its inverse on the image have a common
constant independent of u. The product uses the maximum distance. -/
theorem normalized_metric (x : E d × ℝ) (hx : x ∈ P.normalizedCylinder)
    (y : E d × ℝ) (hy : y ∈ P.normalizedCylinder) :
    dist x y ≤ P.normalizedConstant L * dist (P.normalizedFlow u x) (P.normalizedFlow u y) ∧
    dist (P.normalizedFlow u x) (P.normalizedFlow u y) ≤ P.normalizedConstant L * dist x y := by
  let F : E d × ℝ → E d × ℝ := fun w => (w.1,w.2 * u w.1)
  have hf {w : E d × ℝ} (hw : w ∈ P.normalizedCylinder) :
      F w ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (-P.a) P.R := by
    obtain ⟨ha,hb⟩ := H.normalized_times hw
    exact P.strip_subset_tube ⟨hw.1,ha,hb.trans (H.range _ hw.1).2⟩
  have hfm := P.metric (F x) (hf hx) (F y) (hf hy)
  obtain ⟨ht,ht'⟩ := H.normalized_time_bounds x hx y hy
  have h1 : 1 ≤ P.timeFactor L := le_max_left _ _
  have ha : P.upper + (L:ℝ) ≤ P.timeFactor L := (le_max_left _ _).trans (le_max_right _ _)
  have hb : (1 + (L:ℝ))/(P.lower/2) ≤ P.timeFactor L :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hcost := zero_le_one.trans h1
  have hwide (a : ℝ) (h : 0 ≤ a) : a ≤ P.timeFactor L * a :=
    (one_mul a).symm.le.trans (mul_le_mul_of_nonneg_right h1 h)
  have hd : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hv : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hD : dist x.1 y.1 ≤ dist (F x) (F y) := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hV : dist (x.2*u x.1) (y.2*u y.1) ≤ dist (F x) (F y) := by
    rw [Prod.dist_eq]
    exact le_max_right _ _
  have hdown : dist x y ≤ P.timeFactor L * dist (F x) (F y) := by
    rw [Prod.dist_eq]
    refine max_le (hD.trans (hwide _ dist_nonneg)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hb dist_nonneg)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (half_pos P.lower_pos)).mpr
    rw [add_mul,one_mul]
    exact ht'.trans (add_le_add hV (mul_le_mul_of_nonneg_left hD L.coe_nonneg))
  have hup : dist (F x) (F y) ≤ P.timeFactor L * dist x y := by
    rw [Prod.dist_eq]
    refine max_le (hd.trans (hwide _ dist_nonneg)) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha dist_nonneg)
    rw [add_mul]
    exact ht.trans (add_le_add
      (mul_le_mul_of_nonneg_left hv (P.lower_pos.le.trans P.lower_upper))
      (mul_le_mul_of_nonneg_left hd L.coe_nonneg))
  change dist x y ≤ P.timeFactor L * P.metricConstant * dist (P.flow (F x)) (P.flow (F y)) ∧
    dist (P.flow (F x)) (P.flow (F y)) ≤ P.timeFactor L * P.metricConstant * dist x y
  constructor
  · have hlow := (div_le_iff₀ P.metricConstant_pos).mp hfm.1
    rw [mul_comm _ P.metricConstant] at hlow
    rw [mul_assoc]
    exact hdown.trans (mul_le_mul_of_nonneg_left hlow hcost)
  · rw [mul_comm (P.timeFactor L),mul_assoc]
    exact hfm.2.trans (mul_le_mul_of_nonneg_left hup P.metricConstant_pos.le)

end TubeHeight

namespace ShortHeight
variable (H : ShortHeight P u L)
include H

theorem tubeHeight : P.TubeHeight u L := ⟨H.lip,H.range⟩

theorem normalized_times {x : E d × ℝ} (hx : x ∈ P.normalizedCylinder) :
    0 ≤ x.2 * u x.1 ∧ x.2 * u x.1 ≤ u x.1 :=
  H.tubeHeight.normalized_times hx

theorem normalized_image :
    P.normalizedFlow u '' P.normalizedCylinder = P.closedStrip u :=
  H.tubeHeight.normalized_image

theorem normalized_time_bounds (x : E d × ℝ) (hx : x ∈ P.normalizedCylinder)
    (y : E d × ℝ) (hy : y ∈ P.normalizedCylinder) :
    dist (x.2 * u x.1) (y.2 * u y.1) ≤ P.upper * dist x.2 y.2 + (L:ℝ) * dist x.1 y.1 ∧
    dist x.2 y.2 * (P.lower/2) ≤ dist (x.2 * u x.1) (y.2 * u y.1) +
      (L:ℝ) * dist x.1 y.1 :=
  H.tubeHeight.normalized_time_bounds x hx y hy

theorem normalized_metric (x : E d × ℝ) (hx : x ∈ P.normalizedCylinder)
    (y : E d × ℝ) (hy : y ∈ P.normalizedCylinder) :
    dist x y ≤ P.normalizedConstant L * dist (P.normalizedFlow u x) (P.normalizedFlow u y) ∧
    dist (P.normalizedFlow u x) (P.normalizedFlow u y) ≤ P.normalizedConstant L * dist x y :=
  H.tubeHeight.normalized_metric x hx y hy

theorem normalized_injective : InjOn (P.normalizedFlow u) P.normalizedCylinder := by
  intro x hx y hy hxy
  have h := (H.normalized_metric x hx y hy).1
  rw [hxy,dist_self,mul_zero] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

/-- The closed strip attaches precisely at the original proxy frontier. -/
theorem normalized_seam :
    P.closedStrip u ∩ closure (P.proxy : Set (E d)) = frontier (P.proxy : Set (E d)) := by
  rw [← H.normalized_image]
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨p,s⟩,⟨hp,hs,hs'⟩,rfl⟩,hx⟩
    change 0 ≤ s at hs
    change s ≤ 1 at hs'
    rcases hs.eq_or_lt with he | hpos
    · subst s
      rwa [P.normalized_zero _ _ hp]
    · have hu := H.pos p hp
      have ht : s * u p ≤ P.upper := ((mul_le_mul_of_nonneg_right hs' hu.le).trans_eq
        (one_mul _)).trans (H.range p hp).2
      exact (P.positive_fiber_exterior p hp (s*u p) ⟨mul_pos hpos hu,ht⟩ hx).elim
  · intro p hp
    exact ⟨⟨(p,0),⟨hp,le_rfl,zero_le_one⟩,P.normalized_zero u p hp⟩,
      frontier_subset_closure hp⟩

end ShortHeight

/-- Normalized time of the j-th interface at level m. -/
def dyadicTime (m j : ℕ) : ℝ := (j : ℝ) * heightScale m

theorem dyadicTime_step (m j : ℕ) :
    dyadicTime m (j+1) = dyadicTime m j + heightScale m := by
  unfold dyadicTime
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem dyadicTime_strict (m : ℕ) : StrictMono (dyadicTime m) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hij : (i : ℝ) < (j : ℝ))
    (heightScale_pos m)

theorem dyadicTime_end (m : ℕ) : dyadicTime m (2^m) = 1 := by
  unfold dyadicTime heightScale
  push_cast
  rw [← mul_pow]
  norm_num

def normalizedLayer (P : FixedFlowHeight Ω) (m : ℕ) (j : Fin (2^m)) : Set (E d × ℝ) :=
  frontier (P.proxy : Set (E d)) ×ˢ Icc (dyadicTime m j.val) (dyadicTime m (j.val+1))

theorem normalized_layer_subset (P : FixedFlowHeight Ω) (m : ℕ) (j : Fin (2^m)) :
    P.normalizedLayer m j ⊆ P.normalizedCylinder := by
  rintro x ⟨hx,ha,hb⟩
  refine ⟨hx,?_,?_⟩
  · exact (mul_nonneg (Nat.cast_nonneg j.val) (heightScale_pos m).le).trans ha
  · have hj : j.val + 1 ≤ 2^m := j.isLt
    exact hb.trans (((dyadicTime_strict m).monotone hj).trans_eq (dyadicTime_end m))

theorem dyadicTime_cover (m n : ℕ) (hn : 0 < n) (t : ℝ) (ht : t ∈ Icc 0 (dyadicTime m n)) :
    ∃ j : Fin n, t ∈ Icc (dyadicTime m j.val) (dyadicTime m (j.val+1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : dyadicTime m n ≤ t
    · exact ⟨⟨n,Nat.lt_succ_self n⟩,h,ht.2⟩
    have hpos : 0 < n := by
      by_contra hn0
      have he : n = 0 := by omega
      apply h
      rw [he,dyadicTime,Nat.cast_zero,zero_mul]
      exact ht.1
    obtain ⟨j,hj⟩ := ih hpos ⟨ht.1,(lt_of_not_ge h).le⟩
    exact ⟨⟨j.val,Nat.lt_succ_of_lt j.isLt⟩,hj⟩

theorem normalized_layer_cover (P : FixedFlowHeight Ω) (m : ℕ) :
    (⋃ j : Fin (2^m), P.normalizedLayer m j) = P.normalizedCylinder := by
  apply Subset.antisymm (iUnion_subset (P.normalized_layer_subset m))
  intro x hx
  have ht : x.2 ∈ Icc 0 (dyadicTime m (2^m)) := by rw [dyadicTime_end]; exact hx.2
  obtain ⟨j,hj⟩ := dyadicTime_cover m (2^m) (by positivity) x.2 ht
  exact mem_iUnion.mpr ⟨j,hx.1,hj⟩

namespace ShortHeight
variable (H : ShortHeight P u L)
include H

theorem closedStrip_layers (m : ℕ) :
    P.closedStrip u = ⋃ j : Fin (2^m), P.normalizedFlow u '' P.normalizedLayer m j := by
  rw [← H.normalized_image,← P.normalized_layer_cover m,Set.image_iUnion]

theorem normalized_layer_metric (m : ℕ) (j : Fin (2^m))
    (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d)))
    (q : E d) (hq : q ∈ frontier (P.proxy : Set (E d))) :
    let a := P.normalizedFlow u (p,dyadicTime m j.val)
    let b := P.normalizedFlow u (q,dyadicTime m (j.val+1))
    max (dist p q) (heightScale m) / P.normalizedConstant L ≤ dist a b ∧
      dist a b ≤ P.normalizedConstant L * max (dist p q) (heightScale m) := by
  have hj := (dyadicTime_strict m (Nat.lt_succ_self j.val)).le
  have h := H.normalized_metric (p,dyadicTime m j.val)
    (P.normalized_layer_subset m j ⟨hp,le_rfl,hj⟩) (q,dyadicTime m (j.val+1))
    (P.normalized_layer_subset m j ⟨hq,hj,le_rfl⟩)
  have he : dist (p,dyadicTime m j.val) (q,dyadicTime m (j.val+1)) =
      max (dist p q) (heightScale m) := by
    rw [Prod.dist_eq]
    change max (dist p q) (dist (dyadicTime m j.val) (dyadicTime m (j.val+1))) = _
    rw [dyadicTime_step,dist_comm (dyadicTime m j.val),Real.dist_eq,add_sub_cancel_left,
      abs_of_pos (heightScale_pos m)]
  rw [he] at h
  exact ⟨(div_le_iff₀ (P.normalizedConstant_pos L)).mpr
    (h.1.trans_eq (mul_comm _ _)),h.2⟩

theorem normalized_layer_width (m : ℕ) (j : Fin (2^m))
    (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d))) :
    let a := P.normalizedFlow u (p,dyadicTime m j.val)
    let b := P.normalizedFlow u (p,dyadicTime m (j.val+1))
    heightScale m / P.normalizedConstant L ≤ dist a b ∧
      dist a b ≤ P.normalizedConstant L * heightScale m := by
  simpa only [dist_self,max_eq_right (heightScale_pos m).le] using
    H.normalized_layer_metric m j p hp p hp

/-- A layer over a patch with diameter at most A times the scale has
a physical diameter bounded by the same scale times a fixed factor. -/
theorem normalized_layer_upper (m : ℕ) (j : Fin (2^m))
    {x y : E d × ℝ} (hx : x ∈ P.normalizedLayer m j) (hy : y ∈ P.normalizedLayer m j)
    {A : ℝ} (hA : dist x.1 y.1 ≤ A * heightScale m) :
    dist (P.normalizedFlow u x) (P.normalizedFlow u y) ≤
      P.normalizedConstant L * max A 1 * heightScale m := by
  have ht : dist x.2 y.2 ≤ heightScale m := by
    have hx' : x.2 ∈ Icc (dyadicTime m j.val) (dyadicTime m (j.val+1)) := hx.2
    have hy' : y.2 ∈ Icc (dyadicTime m j.val) (dyadicTime m (j.val+1)) := hy.2
    rw [dyadicTime_step,mem_Icc] at hx' hy'
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith [hx'.1,hx'.2,hy'.1,hy'.2]
  rw [mul_assoc]
  refine (H.normalized_metric x (P.normalized_layer_subset m j hx)
    y (P.normalized_layer_subset m j hy)).2.trans
    (mul_le_mul_of_nonneg_left ?_ (P.normalizedConstant_pos L).le)
  rw [Prod.dist_eq]
  exact max_le (hA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (heightScale_pos m).le))
    (ht.trans ((one_mul _).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (heightScale_pos m).le)))

/-- The common face of adjacent full layers is exactly the interface
at their shared normalized time. -/
theorem normalized_layers_inter (m : ℕ) (i j : Fin (2^m)) (hij : i.val+1 = j.val) :
    (P.normalizedFlow u '' P.normalizedLayer m i) ∩
        (P.normalizedFlow u '' P.normalizedLayer m j) =
      (fun p => P.normalizedFlow u (p,dyadicTime m j.val)) ''
        frontier (P.proxy : Set (E d)) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨p,t⟩,hx,rfl⟩,⟨y,hy,he⟩⟩
    have hyx := H.normalized_injective (P.normalized_layer_subset m j hy)
      (P.normalized_layer_subset m i hx) he
    subst y
    have hle : t ≤ dyadicTime m (i.val+1) := hx.2.2
    rw [hij] at hle
    have ht : t = dyadicTime m j.val := le_antisymm hle hy.2.1
    exact ⟨p,hx.1,by rw [ht]⟩
  · rintro _ ⟨p,hp,rfl⟩
    have hi := (dyadicTime_strict m (Nat.lt_succ_self i.val)).le
    have hj := (dyadicTime_strict m (Nat.lt_succ_self j.val)).le
    rw [Nat.succ_eq_add_one,hij] at hi
    have htop : dyadicTime m j.val ≤ dyadicTime m (i.val+1) :=
      (congrArg (dyadicTime m) hij).symm.le
    exact ⟨⟨(p,dyadicTime m j.val),⟨hp,hi,htop⟩,rfl⟩,
      ⟨(p,dyadicTime m j.val),⟨hp,le_rfl,hj⟩,rfl⟩⟩

theorem normalized_layers_disjoint (m : ℕ) (i j : Fin (2^m)) (hij : i.val+1 < j.val) :
    Disjoint (P.normalizedFlow u '' P.normalizedLayer m i)
      (P.normalizedFlow u '' P.normalizedLayer m j) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hyx := H.normalized_injective (P.normalized_layer_subset m j hy)
    (P.normalized_layer_subset m i hx) he
  subst y
  exact (dyadicTime_strict m hij).not_ge (hy.2.1.trans hx.2.2)

end ShortHeight
end RitzPk.Completion.Public.FixedFlowHeight
