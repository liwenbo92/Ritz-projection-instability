import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-!
Genuine physical inradius as the supremum of radii of actual contained balls.

Nonempty bounded carriers in a nontrivial real normed space have a nonempty,
bounded set of such radii. The quantitative upper bound uses the actual diameter
of a closed ball. Shape bounds below are deduced from an exhibited physical
contained ball, rather than from an assumed lower bound on an assigned radius.
-/

set_option autoImplicit false
open Set Metric

namespace RitzMain.Geometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- All nonnegative radii of genuine physical closed balls contained in S. -/
def inscribedRadii (S : Set F) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ c : F, closedBall c r ⊆ S}

/-- The actual supremal contained-ball radius. Its meaningful bounds below
require a nonempty bounded carrier and a nontrivial real ambient space. -/
noncomputable def physicalInradius (S : Set F) : ℝ := sSup (inscribedRadii S)

theorem zero_mem_inscribedRadii {S : Set F} (hS : S.Nonempty) :
    (0 : ℝ) ∈ inscribedRadii S := by
  obtain ⟨c, hc⟩ := hS
  refine ⟨le_rfl, c, ?_⟩
  simpa only [closedBall_zero, singleton_subset_iff] using hc

theorem inscribedRadii_nonempty {S : Set F} (hS : S.Nonempty) :
    (inscribedRadii S).Nonempty := ⟨0, zero_mem_inscribedRadii hS⟩

variable [Nontrivial F]

/-- The exact ball diameter prevents unbounded positive inscribed radii in a
bounded carrier. Both nonnegativity and the actual ball inclusion are used. -/
theorem two_mul_radius_le_diam {S : Set F} (hS : Bornology.IsBounded S)
    {r : ℝ} (hr : r ∈ inscribedRadii S) : 2 * r ≤ Metric.diam S := by
  obtain ⟨hr0, c, hball⟩ := hr
  have hdiam := Metric.diam_mono hball hS
  simpa only [Metric.diam_closedBall_eq c hr0] using hdiam

theorem inscribedRadii_bddAbove {S : Set F} (hS : Bornology.IsBounded S) :
    BddAbove (inscribedRadii S) := by
  refine ⟨Metric.diam S / 2, ?_⟩
  intro r hr
  have h := two_mul_radius_le_diam hS hr
  linarith

theorem le_physicalInradius_of_mem {S : Set F} (hS : Bornology.IsBounded S)
    {r : ℝ} (hr : r ∈ inscribedRadii S) : r ≤ physicalInradius S :=
  le_csSup (inscribedRadii_bddAbove hS) hr

/-- Every actual contained nonnegative-radius ball gives a lower bound on the
genuine supremal radius. -/
theorem le_physicalInradius_of_closedBall {S : Set F} (hS : Bornology.IsBounded S)
    {c : F} {r : ℝ} (hr : 0 ≤ r) (hball : closedBall c r ⊆ S) :
    r ≤ physicalInradius S :=
  le_physicalInradius_of_mem hS ⟨hr, c, hball⟩

theorem physicalInradius_nonneg {S : Set F} (hne : S.Nonempty)
    (hS : Bornology.IsBounded S) : 0 ≤ physicalInradius S :=
  le_physicalInradius_of_mem hS (zero_mem_inscribedRadii hne)

theorem physicalInradius_le_half_diam {S : Set F} (hne : S.Nonempty)
    (hS : Bornology.IsBounded S) : physicalInradius S ≤ Metric.diam S / 2 := by
  apply csSup_le (inscribedRadii_nonempty hne)
  intro r hr
  have h := two_mul_radius_le_diam hS hr
  linarith

/-- Explicit finite two-sided bounds justify use of the real supremum on every
nonempty bounded carrier. No empty or unbounded totalization is used. -/
theorem physicalInradius_bounds {S : Set F} (hne : S.Nonempty)
    (hS : Bornology.IsBounded S) :
    0 ≤ physicalInradius S ∧ physicalInradius S ≤ Metric.diam S / 2 :=
  ⟨physicalInradius_nonneg hne hS, physicalInradius_le_half_diam hne hS⟩

theorem physicalInradius_pos_of_closedBall {S : Set F} (hS : Bornology.IsBounded S)
    {c : F} {r : ℝ} (hr : 0 < r) (hball : closedBall c r ⊆ S) :
    0 < physicalInradius S :=
  hr.trans_le (le_physicalInradius_of_closedBall hS hr.le hball)

/-- A genuine physical shape-ratio bound from a diameter upper bound and an
actual contained ball at the same positive scale. The inradius lower bound is
proved from the contained ball, not supplied as a separate hypothesis. -/
theorem physical_shape_ratio_of_closedBall {S : Set F}
    (hne : S.Nonempty) (hS : Bornology.IsBounded S)
    {H a b : ℝ} (hH : 0 < H) (ha : 0 < a) (hb : 0 < b)
    (hdiam : Metric.diam S ≤ b * H) {c : F}
    (hball : closedBall c (a * H) ⊆ S) :
    0 < physicalInradius S ∧ Metric.diam S / physicalInradius S ≤ b / a := by
  have hfinite := physicalInradius_bounds hne hS
  have hlower : a * H ≤ physicalInradius S :=
    le_physicalInradius_of_closedBall hS (mul_pos ha hH).le hball
  have hpos : 0 < physicalInradius S := (mul_pos ha hH).trans_le hlower
  refine ⟨hpos, ?_⟩
  calc
    Metric.diam S / physicalInradius S ≤ (b * H) / physicalInradius S :=
      div_le_div_of_nonneg_right hdiam hfinite.1
    _ ≤ (b * H) / (a * H) :=
      div_le_div_of_nonneg_left (mul_pos hb hH).le (mul_pos ha hH) hlower
    _ = b / a := by field_simp [ha.ne', hH.ne']

end RitzMain.Geometry
