import RitzMain.Analysis.L2WeakGradient
import RitzMain.Realization.InradiusBarycentricDerivative
import Mathlib.Analysis.Calculus.FDeriv.Basic

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.Completion.FixedNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric Filter
open scoped Classical BigOperators Topology

variable {d : ℕ}

/-- The first-order remainder estimate follows from the actual derivative
at x, without assuming differentiability at any neighboring point. -/
theorem remainder_bound_map {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E d → V} {A : E d →L[ℝ] V}
    {x : E d} (hf : HasFDerivAt f A x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : E d, dist y x < δ →
      ‖f y-f x-A (y-x)‖ ≤ ε*‖y-x‖ := by
  have ht := hasFDerivAt_iff_tendsto.mp hf
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp
    (ht.eventually (gt_mem_nhds hε))
  refine ⟨δ,hδ,?_⟩
  intro y hy
  by_cases he : y=x
  · subst y
    simp only [sub_self,map_zero,norm_zero,mul_zero,le_refl]
  have hnorm : 0 < ‖y-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hquot : ‖f y-f x-A (y-x)‖ / ‖y-x‖ < ε := by
    simpa only [div_eq_mul_inv,mul_comm] using! hball (Metric.mem_ball.mpr hy)
  exact ((div_lt_iff₀ hnorm).mp hquot).le

theorem remainder_bound_of_hasFDerivAt {f : E d → ℝ} {A : E d →L[ℝ] ℝ}
    {x : E d} (hf : HasFDerivAt f A x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : E d, dist y x < δ →
      ‖f y-f x-A (y-x)‖ ≤ ε*‖y-x‖ :=
  remainder_bound_map hf hε

/-- Actual reference shape converts a bound on all vertex remainders
into an operator-norm bound for the full affine nodal derivative. -/
theorem nodalDerivative_error_le_of_remainders
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (f : E d → ℝ)
    (x : E d) (A : E d →L[ℝ] ℝ) {κ ε : ℝ}
    (hε : 0 ≤ ε)
    (hir : 0 < physicalInradius (convexHull ℝ (range b)))
    (hshape : diam (convexHull ℝ (range b)) /
      physicalInradius (convexHull ℝ (range b)) ≤ κ)
    (hremainder : ∀ a : Fin (d+1),
      ‖f (b a)-f x-A (b a-x)‖ ≤ ε*diam (convexHull ℝ (range b))) :
    ‖nodalDerivative b (f ∘ b)-A‖ ≤ ((d+1 : ℕ) : ℝ)*κ*ε := by
  rw [nodalDerivative_sub_firstOrder]
  have hcoord : (∑ a, ‖coordDerivative b a‖)*diam (convexHull ℝ (range b)) ≤
      ((d+1 : ℕ) : ℝ)*κ := by
    simpa only [Fintype.card_fin] using
      sum_coordDerivative_mul_diam_le_of_shape b hir hshape
  calc
    _ ≤ ∑ a, ‖coordDerivative b a‖*‖f (b a)-f x-A (b a-x)‖ :=
      nodalDerivative_norm_le _ _
    _ ≤ ∑ a, ‖coordDerivative b a‖*(ε*diam (convexHull ℝ (range b))) := by
      apply Finset.sum_le_sum
      intro a _
      exact mul_le_mul_of_nonneg_left (hremainder a) (norm_nonneg _)
    _ = ((∑ a, ‖coordDerivative b a‖)*diam (convexHull ℝ (range b)))*ε := by
      rw [← Finset.sum_mul]
      ring
    _ ≤ (((d+1 : ℕ) : ℝ)*κ)*ε := mul_le_mul_of_nonneg_right hcoord hε

/-- A Lipschitz bound on the actual reference simplex controls the
nodal derivative uniformly through its genuine shape ratio. -/
theorem nodalDerivative_norm_le_of_lipschitzOn
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) {f : E d → ℝ} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (convexHull ℝ (range b))) {κ : ℝ}
    (hir : 0 < physicalInradius (convexHull ℝ (range b)))
    (hshape : diam (convexHull ℝ (range b)) /
      physicalInradius (convexHull ℝ (range b)) ≤ κ) :
    ‖nodalDerivative b (f ∘ b)‖ ≤ ((d+1 : ℕ) : ℝ)*κ*(L : ℝ) := by
  let a₀ : Fin (d+1) := ⟨0,Nat.zero_lt_succ d⟩
  have hrem (a : Fin (d+1)) :
      ‖f (b a)-f (b a₀)-(0 : E d →L[ℝ] ℝ) (b a-b a₀)‖ ≤
        (L : ℝ)*diam (convexHull ℝ (range b)) := by
    simpa only [ContinuousLinearMap.zero_apply,sub_zero,dist_eq_norm] using
      (hf.dist_le_mul (b a) (subset_convexHull ℝ _ (mem_range_self a))
        (b a₀) (subset_convexHull ℝ _ (mem_range_self a₀))).trans
        (mul_le_mul_of_nonneg_left
          (dist_le_diam_of_mem ((finite_range b).isCompact_convexHull ℝ).isBounded
            (subset_convexHull ℝ _ (mem_range_self a))
            (subset_convexHull ℝ _ (mem_range_self a₀))) L.coe_nonneg)
  have h := nodalDerivative_error_le_of_remainders b f (b a₀) 0 L.coe_nonneg
    hir hshape hrem
  simpa only [sub_zero] using h

/-- One genuine radius works for every shape-controlled simplex
containing the point. The simplex, its orientation, and its vertices
may all vary after that radius has been selected. -/
theorem nodalDerivative_close_of_small_simplex {f : E d → ℝ}
    {A : E d →L[ℝ] ℝ} {x : E d} (hf : HasFDerivAt f A x)
    {κ : ℝ} (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ b : AffineBasis (Fin (d+1)) ℝ (E d),
        x ∈ convexHull ℝ (range b) →
        0 < physicalInradius (convexHull ℝ (range b)) →
        diam (convexHull ℝ (range b)) /
          physicalInradius (convexHull ℝ (range b)) ≤ κ →
        diam (convexHull ℝ (range b)) < δ →
        ‖nodalDerivative b (f ∘ b)-A‖ < ε := by
  let C : ℝ := ((d+1 : ℕ) : ℝ)*κ
  have hC : 0 < C := mul_pos (by positivity) hκ
  obtain ⟨δ,hδ,hrem⟩ := remainder_bound_of_hasFDerivAt hf
    (div_pos hε (mul_pos (by norm_num : (0:ℝ) < 2) hC))
  refine ⟨δ,hδ,?_⟩
  intro b hx hir hshape hdiam
  have hvertex (a : Fin (d+1)) : dist (b a) x ≤ diam (convexHull ℝ (range b)) :=
    dist_le_diam_of_mem ((finite_range b).isCompact_convexHull ℝ).isBounded
      (subset_convexHull ℝ _ (mem_range_self a)) hx
  have hb : ‖nodalDerivative b (f ∘ b)-A‖ ≤ C*(ε/(2*C)) :=
    nodalDerivative_error_le_of_remainders b f x A (by positivity) hir hshape (fun a =>
      (hrem (b a) ((hvertex a).trans_lt hdiam)).trans
        (mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hvertex a)
          (by positivity)))
  have he : C*(ε/(2*C)) = ε/2 := by field_simp [ne_of_gt hC] <;> ring
  rw [he] at hb
  exact hb.trans_lt (by linarith)

/-- Full nodal derivatives on any actual shrinking, uniformly shaped
simplex sequence converge at every differentiability point they contain. -/
theorem nodalDerivative_tendsto_of_hasFDerivAt
    (b : ℕ → AffineBasis (Fin (d+1)) ℝ (E d))
    {f : E d → ℝ} {A : E d →L[ℝ] ℝ} {x : E d}
    (hf : HasFDerivAt f A x) {κ : ℝ} (hκ : 0 < κ)
    (hx : ∀ j, x ∈ convexHull ℝ (range (b j)))
    (hir : ∀ j, 0 < physicalInradius (convexHull ℝ (range (b j))))
    (hshape : ∀ j, diam (convexHull ℝ (range (b j))) /
      physicalInradius (convexHull ℝ (range (b j))) ≤ κ)
    (hdiam : Tendsto (fun j => diam (convexHull ℝ (range (b j)))) atTop (𝓝 0)) :
    Tendsto (fun j => nodalDerivative (b j) (f ∘ b j)) atTop (𝓝 A) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := nodalDerivative_close_of_small_simplex hf hκ hε
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hdiam.eventually (gt_mem_nhds hδ))
  refine ⟨J,fun j hj => ?_⟩
  simpa only [dist_eq_norm] using hclose (b j) (hx j) (hir j) (hshape j) (hJ j hj)

end RitzPk.Completion.FixedNodal
