import RitzPk.Completion.Public.FlowGraph
import RitzPk.Completion.Public.VerticalDirection
import RitzPk.Completion.Geometry.ConeChart

/-!
# Uniform one-sided charts for a whole band of shifted heights

To compare two nearby boundary points, travel in one actual fibre by
the signed time that would cancel their projected vertical separation.
The inverse cylinder estimate controls this time by the distance to the
other graph point. Absorb the time-linearization error. The same estimate
on a ball about the fibre point transports the sign to the straight axis.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric InnerProductSpace
open RitzPk.Completion.Geometry
open scoped NNReal Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {P : FixedFlowHeight Ω}
  {u : E d → ℝ} {L : ℝ≥0}

def gapCost (P : FixedFlowHeight Ω) (L : ℝ≥0) : ℝ := (1+(L:ℝ))*P.metricConstant

theorem cost_ge (P : FixedFlowHeight Ω) (L : ℝ≥0) :
    P.metricConstant ≤ P.gapCost L := by
  unfold gapCost
  rw [add_mul,one_mul]
  exact le_add_of_nonneg_right (mul_nonneg L.coe_nonneg P.metricConstant_pos.le)

theorem cost_pos (P : FixedFlowHeight Ω) (L : ℝ≥0) : 0 < P.gapCost L :=
  P.metricConstant_pos.trans_le (P.cost_ge L)

theorem ShortHeight.gap_dist (H : ShortHeight P u L)
    {p q : E d} (hp : p ∈ frontier (P.proxy : Set (E d)))
    (hq : q ∈ frontier (P.proxy : Set (E d)))
    (s : ℝ) (hs : s ∈ Icc (-P.a) P.R) :
    |s-u q| ≤ P.gapCost L * dist (P.flow (q,s)) (P.cap u p) := by
  let D := dist (q,s) (p,u p)
  have h : D ≤ P.metricConstant * dist (P.flow (q,s)) (P.cap u p) := by
    rw [mul_comm]
    exact (div_le_iff₀ P.metricConstant_pos).mp
      (P.metric (q,s) ⟨hq,hs⟩ _ (P.strip_subset_tube (H.tube p hp))).1
  have hd : D = max (dist q p) (dist s (u p)) := by simp only [D,Prod.dist_eq]
  rw [← Real.dist_eq]
  calc
    _ ≤ dist s (u p) + dist (u p) (u q) := dist_triangle _ _ _
    _ ≤ D + (L : ℝ)*D := by
      rw [hd,dist_comm (u p) (u q)]
      exact add_le_add (le_max_right _ _)
        ((H.lip.dist_le_mul _ hq _ hp).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) L.coe_nonneg))
    _ = (1+(L:ℝ))*D := by ring
    _ ≤ _ := by
      unfold gapCost
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h (by positivity)

/-- A common axis only needs to approximate increments in the time
variable, even at nondifferentiability points of the base height. -/
structure Axis (P : FixedFlowHeight Ω) (u : E d → ℝ) (L : ℝ≥0)
    (p n : E d) (r b : ℝ) : Prop where
  base : p ∈ frontier (P.proxy : Set (E d))
  unit : ‖n‖ = 1
  slow : 1/P.metricConstant ≤ b
  fast : b ≤ P.metricConstant
  small : r ≤ P.lower/4
  margin : r ≤ (P.R-P.upper)/2
  inc : ∀ q ∈ frontier (P.proxy : Set (E d)), dist q p ≤ r →
    ∀ s t : ℝ, |s-u p| ≤ r → |t-u p| ≤ r →
      dist (P.flow (q,t)-P.flow (q,s)) ((t-s) • (b • n)) ≤
        (1/(2*P.gapCost L))*|t-s|

def patch (P : FixedFlowHeight Ω) (r : ℝ) := r/(4*P.metricConstant)

namespace Axis
variable {p n : E d} {r b : ℝ} (V : Axis P u L p n r b)
include V

theorem speed : 0 < b := (div_pos one_pos P.metricConstant_pos).trans_le V.slow

theorem time_le (a : ℝ) : |a/b| ≤ P.metricConstant * |a| := by
  rw [abs_div,abs_of_pos V.speed,div_le_iff₀ V.speed]
  have h := (div_le_iff₀ P.metricConstant_pos).mp V.slow
  calc
    |a| ≤ |a| *(b*P.metricConstant) := le_mul_of_one_le_right (abs_nonneg _) h
    _ = _ := by ring

theorem travel (H : ShortHeight P u L) (hr : 0 < r) {q : E d}
    (hq : q ∈ frontier (P.proxy : Set (E d)))
    (hclose : P.cap u q ∈ ball (P.cap u p) (P.patch r))
    {a : ℝ} (ha : |a| ≤ 2*P.patch r) :
    u q + a/b ∈ Icc (-P.a) P.R ∧
    P.gapCost L * dist (P.flow (q,u q+a/b)) (P.cap u q + a • n) ≤ |a/b|/2 := by
  have hB := P.metricConstant_pos
  have hpatch : P.metricConstant * P.patch r = r/4 := by
    unfold patch
    field_simp
  have hnear : dist (q,u q) (p,u p) ≤ r/4 := by
    rw [← hpatch,mul_comm,← div_le_iff₀ hB]
    exact (P.metric _ (P.strip_subset_tube (H.tube q hq))
      _ (P.strip_subset_tube (H.tube p V.base))).1.trans (mem_ball.mp hclose).le
  rw [Prod.dist_eq] at hnear
  change max (dist q p) (dist (u q) (u p)) ≤ r/4 at hnear
  rw [Real.dist_eq] at hnear
  obtain ⟨hd,hu⟩ := max_le_iff.mp hnear
  have ht : |a/b| ≤ r/2 := by
    apply (V.time_le a).trans
    apply (mul_le_mul_of_nonneg_left ha hB.le).trans
    linarith only [hpatch]
  have hnew : |u q+a/b-u p| ≤ r := by
    rw [show u q+a/b-u p = (u q-u p)+a/b by ring]
    exact (abs_add_le _ _).trans (by linarith)
  constructor
  · obtain ⟨hlo,hhi⟩ := H.range p V.base
    obtain ⟨h₁,h₂⟩ := abs_le.mp hnew
    exact ⟨by linarith [V.small,P.a_pos,P.lower_pos],by linarith [V.margin,P.upper_R]⟩
  · have hw := V.inc q hq (by linarith) (u q) (u q+a/b) (by linarith) hnew
    rw [add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ V.speed.ne'] at hw
    have he : dist (P.flow (q,u q+a/b)) (P.cap u q+a • n) =
        dist (P.flow (q,u q+a/b)-P.flow (q,u q)) (a • n) := by
      rw [dist_eq_norm,dist_eq_norm,cap,sub_add_eq_sub_sub]
    rw [he]
    have hK := P.cost_pos L
    apply (mul_le_mul_of_nonneg_left hw hK.le).trans
    exact le_of_eq (by field_simp)

theorem transverse (H : ShortHeight P u L) (hr : 0 < r) {q w : E d}
    (hq : q ∈ frontier (P.proxy : Set (E d)))
    (hw : w ∈ frontier (P.proxy : Set (E d)))
    (hclose : P.cap u q ∈ ball (P.cap u p) (P.patch r))
    {a : ℝ} (ha : |a| ≤ 2*P.patch r) :
    |a| ≤ 2*P.metricConstant*P.gapCost L * dist (P.cap u q+a • n) (P.cap u w) := by
  obtain ⟨hs,he⟩ := V.travel H hr hq hclose ha
  have h := H.gap_dist hw hq _ hs
  rw [add_sub_cancel_left] at h
  have htri := h.trans (mul_le_mul_of_nonneg_left
    (dist_triangle _ (P.cap u q+a • n) _) (P.cost_pos L).le)
  have hh : |a/b| ≤ 2*P.gapCost L*dist (P.cap u q+a • n) (P.cap u w) := by
    linarith only [he,htri]
  calc
    |a| = |a/b| *b := by rw [abs_div,abs_of_pos V.speed,div_mul_cancel₀ _ V.speed.ne']
    _ ≤ _ := (mul_le_mul hh V.fast V.speed.le ((abs_nonneg _).trans hh)).trans_eq (by ring)

theorem side (H : ShortHeight P u L) (hd : 0 < d) (hr : 0 < r)
    {a : ℝ} (ha : |a| < P.patch r) (hne : a ≠ 0) :
    (a < 0 → P.cap u p+a • n ∈ P.subgraph u) ∧
    (0 < a → P.cap u p+a • n ∉ closure (P.subgraph u)) := by
  have hB := P.metricConstant_pos
  have hK := P.cost_pos L
  have hρ : 0 < P.patch r := (abs_nonneg _).trans_lt ha
  obtain ⟨hs,he⟩ := V.travel H hr V.base (mem_ball_self hρ)
    (a := a) (by linarith)
  let s := u p+a/b
  let z := P.flow (p,s)
  let R := |a/b|/P.gapCost L
  have ht : 0 < |a/b| := abs_pos.mpr (div_ne_zero hne V.speed.ne')
  have hball : P.cap u p+a • n ∈ ball z R := by
    rw [mem_ball,dist_comm]
    exact (lt_div_iff₀ hK).mpr (by rw [mul_comm]; exact he.trans_lt (half_lt_self ht))
  have hz : z ∈ ball z R := mem_ball_self (div_pos ht hK)
  have havoid : Disjoint (ball z R) (frontier (P.subgraph u)) := by
    rw [H.frontier_eq hd]
    apply Set.disjoint_left.mpr
    rintro _ hy ⟨q,hq,rfl⟩
    have h := H.gap_dist hq V.base _ hs
    rw [add_sub_cancel_left] at h
    have hy' := (lt_div_iff₀ hK).mp (mem_ball.mp hy)
    rw [dist_comm,mul_comm] at hy'
    exact h.not_gt hy'
  have hnear : P.metricConstant * dist (P.cap u p) z < u p := by
    have hb : P.metricConstant * |a| < r/4 := by
      have := (lt_div_iff₀ (show 0 < 4*P.metricConstant by positivity)).mp ha
      linarith
    have hs₁ : P.metricConstant * dist z (P.cap u p+a • n) ≤ |a/b|/2 :=
      (mul_le_mul_of_nonneg_right (P.cost_ge L) dist_nonneg).trans he
    have hs₂ : dist (P.cap u p+a • n) (P.cap u p) = |a| := by
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,V.unit,mul_one,Real.norm_eq_abs]
    rw [dist_comm]
    have htri := mul_le_mul_of_nonneg_left
      (dist_triangle z (P.cap u p+a • n) (P.cap u p)) hB.le
    rw [hs₂] at htri
    linarith only [hb,hs₁,V.time_le a,htri,V.small,(H.range p V.base).1,hr]
  rcases convex_subset_or_disjoint_closure_of_disjoint_frontier
      (convex_ball _ _) (H.isOpen hd) havoid with hin | hout
  · refine ⟨fun _ => hin hball, fun h => ?_⟩
    exact (H.outside p V.base s (le_add_of_nonneg_right (div_pos h V.speed).le)
      hs.2 hnear (hin hz)).elim
  · refine ⟨fun h => ?_,fun _ => Set.disjoint_left.mp hout hball⟩
    have hi : z ∈ P.subgraph u :=
      Or.inr ⟨(p,s),⟨V.base,by
        change -P.a < u p+a/b
        have := (le_div_iff₀ (show 0 < 4*P.metricConstant by positivity)).mp ha.le
        linarith [(abs_le.mp (V.time_le a)).1,V.small,(H.range p V.base).1,P.a_pos,P.lower_pos],
        add_lt_of_neg_right _ (div_neg_of_neg_of_pos h V.speed)⟩,rfl⟩
    exact (Set.disjoint_left.mp hout hz (subset_closure hi)).elim

end Axis

/-- The graph constants are chosen before the shifted height and before
any volume triangulation. No smoothness modulus of the shifted height
enters this result. -/
theorem uniform_subgraph_charts (P : FixedFlowHeight Ω) (hd : 0 < d) (L : ℝ≥0) :
    ∃ R : ℝ, ∃ M : ℝ≥0, 0 < R ∧ ∀ u : E d → ℝ, ShortHeight P u L →
      HasUniformLipschitzBoundary (P.subgraph u) R M := by
  have hB := P.metricConstant_pos
  have hK := P.cost_pos L
  obtain ⟨r,hr,hs,hm,hdir⟩ := P.vertical_direction (1/(2*P.gapCost L)) (by positivity)
  let M : ℝ≥0 := ⟨2*P.metricConstant*P.gapCost L,by positivity⟩
  have hρ : 0 < P.patch r := div_pos hr (by positivity)
  have hR : 0 < P.patch r / (4*((M:ℝ)+1)) := by positivity
  refine ⟨_,M,hR,fun u H => ⟨hR,?_⟩⟩
  intro z hz
  have hzp := hz
  rw [H.frontier_eq hd] at hzp
  obtain ⟨p,hp,rfl⟩ := hzp
  obtain ⟨n,b,hn,hb,hb',hi⟩ := hdir p hp (u p) (H.range p hp).1 (H.range p hp).2
  have V : Axis P u L p n r b := ⟨hp,hn,hb,hb',hs,hm,hi⟩
  have hcone : ∀ x ∈ frontier (P.subgraph u), x ∈ ball (P.cap u p) (P.patch r) →
      ∀ y ∈ frontier (P.subgraph u), y ∈ ball (P.cap u p) (P.patch r) →
        |inner ℝ n (x-y)| ≤ (M:ℝ)*‖tangentPart n (x-y)‖ := by
    intro x hx hxc y hy hyc
    let a := inner ℝ n (x-y)
    have ha : |a| ≤ 2*P.patch r := by
      apply (abs_real_inner_le_norm n (x-y)).trans
      rw [hn,one_mul,← dist_eq_norm]
      have h := dist_triangle x (P.cap u p) y
      rw [dist_comm (P.cap u p) y] at h
      linarith [mem_ball.mp hxc,mem_ball.mp hyc]
    have he : dist (y+a • n) x = ‖tangentPart n (x-y)‖ := by
      rw [dist_comm,dist_eq_norm,sub_add_eq_sub_sub] <;> rfl
    rw [H.frontier_eq hd] at hx hy
    obtain ⟨w,hw,rfl⟩ := hx
    obtain ⟨q,hq,rfl⟩ := hy
    rw [← he]
    exact V.transverse H hr hq hw hyc ha
  have hside : ∀ t : ℝ, 0 < t → t < P.patch r →
      P.cap u p-t • n ∈ P.subgraph u ∧ P.cap u p+t • n ∉ closure (P.subgraph u) := by
    intro t ht ht'
    have h₁ := (V.side H hd hr (a := -t) (by rwa [abs_neg,abs_of_pos ht])
      (neg_ne_zero.mpr ht.ne')).1 (neg_neg_of_pos ht)
    have h₂ := (V.side H hd hr (a := t) (by rwa [abs_of_pos ht]) ht.ne').2 ht
    rw [neg_smul,← sub_eq_add_neg] at h₁
    exact ⟨h₁,h₂⟩
  obtain ⟨G,hg,_,hl⟩ := ConeChart.exists_graph (L := M) (H.isOpen hd) hz hn hρ hcone hside
  exact ⟨G,hg,hl.lipschitzOnWith⟩

end RitzPk.Completion.Public.FixedFlowHeight
