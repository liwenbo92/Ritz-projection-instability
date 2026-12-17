import RitzPk.Completion.Geometry.SmoothSublevel
import RitzPk.Completion.Geometry.GaugeLevel

/-!
# The physical smooth inner proxy of a rough gauge

The offset puts the whole closed proxy strictly inside the target.
Approaching a zero at negative times along its own frozen vector gives
the missing inclusion in the closure formula. A negative step from any
original frontier point witnesses nonemptiness of the proxy.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Topology NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω} (B : GaugeLevel A)

def proxy : TopologicalSpace.Opens (E d) :=
  ⟨{x | B.g x < 0},isOpen_lt B.smooth.continuous continuous_const⟩

theorem mem_proxy (p : E d) : p ∈ (B.proxy : Set (E d)) ↔ B.g p < 0 := Iff.rfl

/-- Approach from the negative side at a scale tied to the actual ball. -/
private theorem zero_mem_proxy_closure {p : E d} (hp : B.g p = 0) :
    p ∈ closure (B.proxy : Set (E d)) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let t := min B.T ((ε/2)/(A.L:ℝ))
  have ht : 0 < t := lt_min B.time_pos (div_pos (half_pos hε) A.L_pos)
  have hsmall : t ≤ B.T := min_le_left _ _
  have hs : |-t| ≤ 2*B.T := by
    rw [abs_neg,abs_of_pos ht]
    linarith only [hsmall,B.time_pos]
  have hzero : |(0:ℝ)| ≤ 2*B.T := by rw [abs_zero]; linarith only [B.time_pos]
  have hrise := B.rise_g (B.near_zero hp) hs hzero (neg_nonpos.mpr ht.le)
  rw [A.ray_zero,hp,sub_neg_eq_add,zero_add] at hrise
  refine ⟨A.ray p (-t), (B.mem_proxy _).mpr (sub_pos.mp ((mul_pos A.c_pos ht).trans_le hrise)),?_⟩
  rw [dist_comm]
  apply (A.ray_dist p (-t)).trans_lt
  rw [abs_neg,abs_of_pos ht]
  exact ((le_div_iff₀ A.L_pos).mp (show t ≤ (ε/2)/(A.L:ℝ) from min_le_right _ _)).trans_lt
    (half_lt_self hε)

theorem proxy_closure (p : E d) : p ∈ closure (B.proxy : Set (E d)) ↔ B.g p ≤ 0 := by
  constructor
  · exact fun hp => closure_minimal
      (show (B.proxy : Set (E d)) ⊆ {x | B.g x ≤ 0} from
        fun x hx => ((B.mem_proxy x).mp hx).le)
      (isClosed_le B.smooth.continuous continuous_const) hp
  · intro hp
    rcases hp.eq_or_lt with he | hl
    · exact B.zero_mem_proxy_closure he
    · exact subset_closure ((B.mem_proxy p).mpr hl)

theorem proxy_edge (p : E d) : p ∈ frontier (B.proxy : Set (E d)) ↔ B.g p = 0 := by
  rw [B.proxy.isOpen.frontier_eq]
  change (p ∈ closure (B.proxy : Set (E d)) ∧ ¬ B.g p < 0) ↔ B.g p = 0
  rw [B.proxy_closure,not_lt]
  exact ⟨fun hp => le_antisymm hp.1 hp.2,fun he => ⟨he.le,he.ge⟩⟩

theorem proxy_smooth (m : ℕ) : HasOneSidedRegularBoundary (B.proxy : Set (E d)) m := by
  refine smooth_sublevel B.g B.smooth ?_ m
  intro z hz
  refine ⟨A.V z,A.c,A.r/2,A.c_pos,half_pos A.r_pos,?_⟩
  intro y hy t ht ht'
  exact B.increase z (B.near_zero hz) y hy.le t ht.le
    (ht'.le.trans (half_le_self A.r_pos.le))

theorem proxy_closure_subset : closure (B.proxy : Set (E d)) ⊆ (Ω : Set (E d)) := by
  intro x hx
  apply (A.inside x).mpr
  have hle := (B.proxy_closure x).mp hx
  have hgap : 0 < A.c * B.T / 32 := div_pos (mul_pos A.c_pos B.time_pos) (by norm_num)
  exact (sub_pos.mp (hgap.trans_le (B.offset x).1)).trans_le hle

theorem proxy_subset : (B.proxy : Set (E d)) ⊆ (Ω : Set (E d)) :=
  subset_closure.trans B.proxy_closure_subset

theorem proxy_nonempty (hd : 0 < d) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) : (B.proxy : Set (E d)).Nonempty := by
  obtain ⟨z,hz⟩ := bounded_open_frontier_nonempty hd Ω hΩ hne
  have he := (A.edge z).mp hz
  have hz' : |A.f z| ≤ A.r := by rw [he,abs_zero]; exact A.r_pos.le
  have hs : |-B.T| ≤ 2*B.T := by
    rw [abs_neg,abs_of_pos B.time_pos]
    linarith only [B.time_pos]
  have ht : |(0:ℝ)| ≤ 2*B.T := by rw [abs_zero]; linarith only [B.time_pos]
  have hrise := B.rise_f hz' hs ht (neg_nonpos.mpr B.time_pos.le)
  rw [A.ray_zero,he,sub_neg_eq_add,zero_add] at hrise
  refine ⟨A.ray z (-B.T),(B.mem_proxy _).mpr ?_⟩
  linarith only [hrise,(B.offset (A.ray z (-B.T))).2,mul_pos A.c_pos B.time_pos]

end RitzPk.Completion.Geometry.P18.GaugeLevel
