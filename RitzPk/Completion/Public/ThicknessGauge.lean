import RitzPk.Completion.Core.CompactClearance
import RitzMain.Geometry.SmoothInward
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Intrinsic thickness and strict-core distance

The two thickness equivalences are independent of all seed, meshing and
Ritz constructions.  They concern the actual bounded open set, including
its cracks, and retain strictly positive small-scale thresholds.  Before
using an infimum witness, the proof establishes that the strict core is
nonempty.  A thickness criterion does not assert a regular boundary or
construct a coarse boundary mesh.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def thicknessGauge (Ω : TopologicalSpace.Opens (E d)) (t : ℝ) : ℝ :=
  sSup ((fun y => infDist y (deepInterior (Ω : Set (E d)) t)) '' frontier (Ω : Set (E d)))

def UniformInteriorCorkscrews (Ω : TopologicalSpace.Opens (E d)) : Prop :=
  ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ y ∈ frontier (Ω : Set (E d)),
    ∀ r : ℝ, 0 < r → r < r₀ → ∃ z : E d,
      ball z (c*r) ⊆ (Ω : Set (E d)) ∩ ball y r

def LinearThicknessGauge (Ω : TopologicalSpace.Opens (E d)) : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
    thicknessGauge Ω t ≤ C*t

def PowerInteriorThickness (Ω : TopologicalSpace.Opens (E d)) (p : ℝ) : Prop :=
  ∃ c r₀ : ℝ, 0 < c ∧ 0 < r₀ ∧ ∀ y ∈ frontier (Ω : Set (E d)),
    ∀ r : ℝ, 0 < r → r < r₀ → ∃ z : E d,
      ball z (c*r^p) ⊆ (Ω : Set (E d)) ∩ ball y r

def PowerThicknessGauge (Ω : TopologicalSpace.Opens (E d)) (p : ℝ) : Prop :=
  ∃ C t₀ : ℝ, 0 < C ∧ 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t < t₀ →
    thicknessGauge Ω t ≤ C*t^(1/p)

/-- Compactness of the actual frontier makes the real supremum legitimate.
It is bounded even when a large threshold has an empty strict core; later
near-minimizer steps additionally prove core nonemptiness. -/
theorem thicknessGauge_values_bddAbove
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (t : ℝ) :
    BddAbove ((fun y => infDist y (deepInterior (Ω : Set (E d)) t)) ''
      frontier (Ω : Set (E d))) := by
  have hc : IsCompact (frontier (Ω : Set (E d))) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  exact hc.bddAbove_image (continuous_infDist_pt _).continuousOn

theorem infDist_le_thicknessGauge
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (t : ℝ)
    {y : E d} (hy : y ∈ frontier (Ω : Set (E d))) :
    infDist y (deepInterior (Ω : Set (E d)) t) ≤ thicknessGauge Ω t :=
  le_csSup (thicknessGauge_values_bddAbove hΩ t) ⟨y, hy, rfl⟩

theorem thicknessGauge_le_of_boundary_bound
    (hfront : (frontier (Ω : Set (E d))).Nonempty) (t B : ℝ)
    (h : ∀ y ∈ frontier (Ω : Set (E d)),
      infDist y (deepInterior (Ω : Set (E d)) t) ≤ B) :
    thicknessGauge Ω t ≤ B := by
  apply csSup_le (hfront.image _)
  rintro a ⟨y, hy, rfl⟩
  exact h y hy

theorem thicknessGauge_nonneg
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hfront : (frontier (Ω : Set (E d))).Nonempty) (t : ℝ) :
    0 ≤ thicknessGauge Ω t := by
  obtain ⟨y, hy⟩ := hfront
  exact infDist_nonneg.trans (infDist_le_thicknessGauge hΩ t hy)

/-- This lower bound is asserted only while the strict core is nonempty.
For larger thresholds, real `infDist` of the empty set is not a geometric
distance and is not used. -/
theorem threshold_le_thicknessGauge
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hfront : (frontier (Ω : Set (E d))).Nonempty) (t : ℝ)
    (hcore : (deepInterior (Ω : Set (E d)) t).Nonempty) :
    t ≤ thicknessGauge Ω t := by
  obtain ⟨y, hy⟩ := hfront
  have hdist : t ≤ infDist y (deepInterior (Ω : Set (E d)) t) := by
    apply (le_infDist hcore).mpr
    intro z hz
    have h := hz.2.le.trans (infDist_le_dist_of_mem hy)
    simpa only [dist_comm] using h
  exact hdist.trans (infDist_le_thicknessGauge hΩ t hy)

/-- Monotonicity on the geometrically meaningful nonempty-core range.
The actual open set need not be connected or regular open. -/
theorem thicknessGauge_mono_of_core_nonempty
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    {s t : ℝ} (hst : s ≤ t)
    (hcore : (deepInterior (Ω : Set (E d)) t).Nonempty) :
    thicknessGauge Ω s ≤ thicknessGauge Ω t := by
  apply thicknessGauge_le_of_boundary_bound hfront
  intro y hy
  have hsub : deepInterior (Ω : Set (E d)) t ⊆
      deepInterior (Ω : Set (E d)) s :=
    fun x hx => ⟨hx.1, hst.trans_lt hx.2⟩
  exact (infDist_le_infDist_of_subset hsub hcore).trans
    (infDist_le_thicknessGauge hΩ t hy)

/-- A finite cover of the actual boundary by nearby interior points
gives one small-clearance threshold for the whole boundary.  No geometric
rate or uniform boundary chart is assumed. -/
theorem thicknessGauge_small
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t < δ → thicknessGauge Ω t < ε := by
  classical
  let F : Set (E d) := frontier (Ω : Set (E d))
  have hc : IsCompact F :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hpoint : ∀ y : F, ∃ z ∈ (Ω : Set (E d)), dist y.val z < ε/4 := by
    intro y
    exact Metric.mem_closure_iff.mp (frontier_subset_closure y.property)
      (ε/4) (by positivity)
  choose z hz hdist using hpoint
  let V : F → Set (E d) := fun y => ball y.val (ε/4)
  have hcover : F ⊆ ⋃ y : F, V y := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (by positivity)⟩
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover V (fun _ => isOpen_ball) hcover
  obtain ⟨δ, hδ, hlower⟩ := finite_positive_lower_bound s
    (fun y => infDist (z y) (frontier (Ω : Set (E d)))/2)
    (fun y => half_pos (interior_clearance_pos hfront (hz y)))
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  apply lt_of_le_of_lt (thicknessGauge_le_of_boundary_bound hfront t (ε/2) ?_)
    (half_lt_self hε)
  intro y hy
  obtain ⟨w, hws, hyV⟩ := mem_iUnion₂.mp (hs hy)
  have hpositive := interior_clearance_pos hfront (hz w)
  have hzcore : z w ∈ deepInterior (Ω : Set (E d)) t :=
    ⟨hz w, (ht.trans_le (hlower w hws)).trans (half_lt_self hpositive)⟩
  have hnear : dist y w.val < ε/4 := hyV
  have htriangle := dist_triangle y w.val (z w)
  exact (infDist_le_dist_of_mem hzcore).trans (by linarith [hdist w])

/-- Qualitative convergence is a consequence of boundedness and openness,
without any power-thickness hypothesis.  This is the right-hand limit
at zero used by arbitrary-open clearance families. -/
theorem thicknessGauge_tendsto_zero
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hfront : (frontier (Ω : Set (E d))).Nonempty) :
    Tendsto (thicknessGauge Ω) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := thicknessGauge_small hΩ hfront ε hε
  have hevent : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < δ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)
  filter_upwards [hevent] with t ht
  simpa only [Real.dist_eq, sub_zero,
    abs_of_nonneg (thicknessGauge_nonneg hΩ hfront t)] using hsmall t ht

/-- The forward direction is quantitative: the ball radius is 2t, so its
center belongs to the STRICT core at threshold t.  The boundary search
radius is (2t/c)^(1/p), not a radius with equality clearance. -/
theorem powerGauge_of_interiorThickness
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    (p : ℝ) (hp : 0 < p) (hthick : PowerInteriorThickness Ω p) :
    PowerThicknessGauge Ω p := by
  obtain ⟨c, r₀, hc, hr₀, hballs⟩ := hthick
  let C : ℝ := (2/c)^(1/p)
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C, c*r₀^p/2, hC, by positivity, ?_⟩
  intro t ht ht₀
  let r : ℝ := (2*t/c)^(1/p)
  have hbase : 0 < 2*t/c := by positivity
  have hr : 0 < r := Real.rpow_pos_of_pos hbase _
  have hrpow : r^p = 2*t/c := by
    simpa only [r, one_div] using Real.rpow_inv_rpow hbase.le hp.ne'
  have hbase_lt : 2*t/c < r₀^p := by
    apply (div_lt_iff₀ hc).mpr
    linarith
  have hrlt : r < r₀ := by
    have h := Real.rpow_lt_rpow hbase.le hbase_lt (one_div_pos.mpr hp)
    simpa only [r, one_div, Real.rpow_rpow_inv hr₀.le hp.ne'] using h
  have hradius : c*r^p = 2*t := by
    rw [hrpow]
    field_simp [hc.ne']
  have hformula : r = C*t^(1/p) := by
    dsimp [r, C]
    rw [show 2*t/c = (2/c)*t by ring,
      Real.mul_rpow (by positivity : 0 ≤ 2/c) ht.le]
  rw [← hformula]
  apply thicknessGauge_le_of_boundary_bound hfront
  intro y hy
  obtain ⟨z, hzball⟩ := hballs y hy r hr hrlt
  have hradpos : 0 < c*r^p := by rw [hradius]; positivity
  have hz : z ∈ (Ω : Set (E d)) ∩ ball y r :=
    hzball (mem_ball_self hradpos)
  have hclear : 2*t ≤ infDist z (frontier (Ω : Set (E d))) := by
    rw [← hradius]
    exact radius_le_clearance_of_ball_subset hfront (fun x hx => (hzball hx).1)
  have hzcore : z ∈ deepInterior (Ω : Set (E d)) t :=
    ⟨hz.1, (by linarith : t < 2*t).trans_le hclear⟩
  have hzy : dist z y < r := hz.2
  exact (infDist_le_dist_of_mem hzcore).trans
    (by simpa only [dist_comm] using hzy.le)

/-- The reverse direction first fixes a nonempty strict-core scale.
For A=4(C+1), t=(r/A)^p is small enough, its p-th root is r/A,
and t≤r/A because p≥1 and r<1.  A true near-minimizer lies within r/2
of the boundary point, leaving room for the entire interior ball. -/
theorem interiorThickness_of_powerGauge
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    (hne : (Ω : Set (E d)).Nonempty) (p : ℝ) (hp : 1 ≤ p)
    (hgauge : PowerThicknessGauge Ω p) : PowerInteriorThickness Ω p := by
  obtain ⟨C, t₀, hC, ht₀, hbound⟩ := hgauge
  obtain ⟨δ, hδ, hnonempty⟩ := small_deepInterior_nonempty hfront hne
  let A : ℝ := 4*(C+1)
  have hA : 4 < A := by dsimp [A]; linarith
  have hApos : 0 < A := by linarith
  have hp0 : 0 < p := by linarith
  refine ⟨(1/A)^p, min 1 (min t₀ δ),
    Real.rpow_pos_of_pos (one_div_pos.mpr hApos) p,
    lt_min (by norm_num) (lt_min ht₀ hδ), ?_⟩
  intro y hy r hr hr₀
  have hr1 : r < 1 := hr₀.trans_le (min_le_left _ _)
  have hrt₀ : r < t₀ := hr₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrδ : r < δ := hr₀.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let t : ℝ := (r/A)^p
  have hs : 0 < r/A := div_pos hr hApos
  have hsquarter : r/A < r/4 := by
    apply (div_lt_div_iff₀ hApos (by norm_num : (0 : ℝ) < 4)).mpr
    nlinarith
  have hs1 : r/A ≤ 1 := by linarith
  have ht : 0 < t := Real.rpow_pos_of_pos hs p
  have ht_le : t ≤ r/A := Real.rpow_le_self_of_le_one hs.le hs1 hp
  have htr : t < r := by linarith
  have htroot : t^(1/p) = r/A := by
    simpa only [t, one_div] using Real.rpow_rpow_inv hs.le hp0.ne'
  have htformula : (1/A)^p*r^p = t := by
    change (1/A)^p*r^p = (r/A)^p
    rw [← Real.mul_rpow (by positivity : 0 ≤ 1/A) hr.le]
    congr 1
    ring
  have hcore : (deepInterior (Ω : Set (E d)) t).Nonempty :=
    hnonempty t (htr.trans hrδ)
  have hdist : infDist y (deepInterior (Ω : Set (E d)) t) < r/2 := by
    have hg := (infDist_le_thicknessGauge hΩ t hy).trans
      (hbound t ht (htr.trans hrt₀))
    rw [htroot] at hg
    have hsmall : C*(r/A) < r/2 := by
      apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      have hratio : C*r*2 < r*A := by dsimp [A]; nlinarith
      have h := (div_lt_iff₀ hApos).mpr hratio
      nlinarith [show C*r*2/A = C*(r/A)*2 by ring]
    exact hg.trans_lt hsmall
  obtain ⟨z, hz, hzy⟩ := (infDist_lt_iff hcore).mp hdist
  refine ⟨z, ?_⟩
  rw [htformula]
  intro x hx
  refine ⟨ball_subset_of_clearance hfront hz.1 hz.2.le hx, ?_⟩
  have hxy : dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
  have hxz : dist x z < t := hx
  have hzy' : dist z y < r/2 := by simpa only [dist_comm] using hzy
  change dist x y < r
  linarith

/-- Both directions concern only the actual bounded open set.  Neither
a coarse mesh nor any instability or approximation premise is introduced. -/
theorem G13_power_thickness_iff_gauge (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (p : ℝ) (hp : 1 ≤ p) :
    PowerInteriorThickness Ω p ↔ PowerThicknessGauge Ω p := by
  have hfront := bounded_open_frontier_nonempty (by omega : 0 < d) Ω hΩ hne
  exact ⟨powerGauge_of_interiorThickness hfront p (by linarith),
    interiorThickness_of_powerGauge hΩ hfront hne p hp⟩

/-- The linear corkscrew criterion is exactly the p=1 case, with all
strict small-scale thresholds retained. -/
theorem G13_corkscrew_iff_gauge (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty) :
    UniformInteriorCorkscrews Ω ↔ LinearThicknessGauge Ω := by
  simpa only [PowerInteriorThickness, PowerThicknessGauge,
    UniformInteriorCorkscrews, LinearThicknessGauge, div_one, Real.rpow_one]
    using G13_power_thickness_iff_gauge hd hΩ hne 1 le_rfl

end RitzPk.Completion.Public
