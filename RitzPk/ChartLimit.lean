import RitzPk.ChartAxis

/-!
# Converse to uniform one-sided Lipschitz exhaustion

A uniform graph scale on the inner domains implies a uniform graph scale
on the limit, with the same slope. The sets may vary nonmonotonically.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.ChartLimit
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric InnerProductSpace Filter
open scoped NNReal Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {z n x y : E d} {r : ℝ} {L : ℝ≥0}

theorem Descent.secants (h : Descent (Ω : Set (E d)) z r n L)
    (hx : x ∈ frontier (Ω : Set (E d))) (hxb : x ∈ ball z r)
    (hy : y ∈ frontier (Ω : Set (E d))) (hyb : y ∈ ball z r) :
    |inner ℝ n (x-y)| ≤ (L:ℝ)*‖tangentPart n (x-y)‖ := by
  have hbound {a b} (ha : a ∈ frontier (Ω : Set (E d))) (hab : a ∈ ball z r)
      (hb : b ∈ frontier (Ω : Set (E d))) (hbb : b ∈ ball z r) :
      inner ℝ n (a-b) ≤ (L:ℝ)*‖tangentPart n (a-b)‖ := by
    by_contra! hl
    rw [Ω.isOpen.frontier_eq] at hb
    exact hb.2 (h.from_closure hab hbb (frontier_subset_closure ha) hl)
  have h₁ := hbound hy hyb hx hxb
  have hn : tangentPart n (y-x) = -tangentPart n (x-y) := by
    rw [← neg_sub x y]
    simp only [tangentPart,inner_neg_right,neg_smul]
    abel
  rw [hn,norm_neg,← neg_sub x y,inner_neg_right] at h₁
  exact abs_le.mpr ⟨by linarith only [h₁],hbound hx hxb hy hyb⟩

theorem Descent.sides (h : Descent (Ω : Set (E d)) z r n L) (hn : ‖n‖ = 1)
    (hz : z ∈ frontier (Ω : Set (E d))) (t : ℝ) (ht : 0 < t) (htr : t < r) :
    z-t • n ∈ (Ω : Set (E d)) ∧ z+t • n ∉ closure (Ω : Set (E d)) := by
  have h0 := mem_ball_self (x := z) (ht.trans htr)
  have hu : z+t • n ∈ ball z r := by
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos ht,hn,mul_one] using htr
  have hl : z-t • n ∈ ball z r := by
    rw [mem_ball,dist_eq_norm,show z - t • n - z = -(t • n) by abel,
      norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hn,mul_one]
    exact htr
  have ha : (L:ℝ)*‖tangentPart n (t • n)‖ < inner ℝ n (t • n) := by
    simpa only [tangentPart_smul_self hn,norm_zero,mul_zero,inner_smul_right,
      real_inner_self_eq_norm_sq,hn,one_pow,mul_one] using ht
  refine ⟨h.from_closure h0 hl (frontier_subset_closure hz) ?_,?_⟩
  · simpa only [Above,sub_sub_cancel] using ha
  · intro hc
    rw [Ω.isOpen.frontier_eq] at hz
    exact hz.2 (h.from_closure hu h0 hc (by simpa only [Above,add_sub_cancel_left] using ha))

end RitzPk.ChartLimit

namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter ChartLimit Completion
open scoped NNReal Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- G14 converse with explicit constants, for pointwise eventual exhaustion.
Only one chart per approximate frontier point is required. -/
theorem uniformChartLimit (D : ℕ → Set (E d)) (r : ℝ) (L : ℝ≥0)
    (hD : ∀ᶠ j in atTop, D j ⊆ (Ω : Set (E d)))
    (hfill : ∀ x ∈ Ω, ∀ᶠ j in atTop, x ∈ D j)
    (hchart : ∀ᶠ j in atTop, HasUniformLipschitzBoundary (D j) r L) :
    HasUniformLipschitzBoundary (Ω : Set (E d)) (r/2 / (4*((L:ℝ)+1))) L := by
  have hr := hchart.exists.choose_spec.1
  refine ⟨by positivity,?_⟩
  intro z hz
  obtain ⟨n,hn,h⟩ := limit_axis hD hfill (eventual_axes hD hfill hchart hz hr)
  obtain ⟨G,he,_,hG⟩ := Geometry.ConeChart.exists_graph Ω.isOpen hz hn (half_pos hr)
    (fun _ hx hxb _ hy hyb => h.secants hx hxb hy hyb) (h.sides hn hz)
  exact ⟨G,he,hG.lipschitzOnWith⟩

theorem G14_converse (D : ℕ → TopologicalSpace.Opens (E d)) (r : ℝ) (L : ℝ≥0)
    (hD : ∀ᶠ j in atTop, D j ≤ Ω)
    (hfill : ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
      ∀ᶠ j in atTop, K ⊆ (D j : Set (E d)))
    (hchart : ∀ᶠ j in atTop, HasUniformLipschitzBoundary (D j : Set (E d)) r L) :
    HasOneSidedLipschitzBoundary (Ω : Set (E d)) := by
  have h := uniformChartLimit (Ω := Ω) (fun j => (D j : Set (E d))) r L hD
    (fun x hx => (hfill {x} isCompact_singleton (singleton_subset_iff.mpr hx)).mono
      (fun _ hj => hj (mem_singleton x))) hchart
  intro z hz
  obtain ⟨G,he,hG⟩ := h.2 z hz
  exact ⟨G,L,by rwa [he]⟩

end RitzPk
