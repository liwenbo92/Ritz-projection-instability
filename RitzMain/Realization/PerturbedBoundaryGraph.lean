import RitzMain.Realization.PerturbedGraphSide

/-! Stability of actual one-sided charts under the NearIdentity isotopy.
The chart keeps its physical axis and uses a controlled smaller radius. -/

set_option autoImplicit false
noncomputable section
open Set Metric InnerProductSpace
open scoped NNReal

namespace RitzMain.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [Nontrivial E]

theorem ambientHomeomorph_sub_sub_le {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) (θ : IsotopyTime) (x y : E) :
    ‖ambientHomeomorph he hk θ x - ambientHomeomorph he hk θ y - (x - y)‖ ≤ (k : ℝ) * ‖x - y‖ := by
  simpa only [ambientHomeomorph_apply, perturbation, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.refl_apply] using
    perturbation_approximates he θ x (mem_univ x) y (mem_univ y)

theorem ambientHomeomorph_shifted_lipschitz {e : E → E} {k : ℝ≥0}
    (he : LipschitzWith k e) (hk : k < 1) (θ : IsotopyTime) (z : E) :
    LipschitzWith (1 + k) (fun x => ambientHomeomorph he hk θ x - z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right, NNReal.coe_add, NNReal.coe_one]
  let u := ambientHomeomorph he hk θ x - ambientHomeomorph he hk θ y
  have htri : ‖u‖ ≤ ‖u - (x - y)‖ + ‖x - y‖ := by
    conv_lhs => rw [← sub_add_cancel u (x - y)]
    exact norm_add_le _ _
  have he' := ambientHomeomorph_sub_sub_le he hk θ x y
  change ‖u - (x - y)‖ ≤ (k : ℝ) * ‖x - y‖ at he'
  change ‖u‖ ≤ (1 + (k : ℝ)) * ‖x - y‖
  nlinarith

/-- With the same physical axis, the actual perturbed domain has a chart of
radius (1-k) times the original radius. The hypothesis k*sqrt(1+M²)<1 is on
the literal graph parametrization, and the radius works for every time. -/
theorem BoundaryGraph.exists_ambientHomeomorph_chart {Ω : Set E} {z : E}
    (G : BoundaryGraph Ω z) {M : ℝ≥0} (hG : LipschitzWith M G.height)
    {e : E → E} {k : ℝ≥0} (he : LipschitzWith k e) (hk : k < 1)
    (hsmall : k * graphParameterFactor M < 1) (θ : IsotopyTime) :
    let F := ambientHomeomorph he hk θ
    ∃ H : BoundaryGraph (F '' Ω) (F z),
      H.axis = G.axis ∧ H.radius = (1 - (k : ℝ)) * G.radius ∧
      LipschitzWith (((1 + k) * graphParameterFactor M) * (1 - k * graphParameterFactor M)⁻¹)
        H.height := by
  let F := ambientHomeomorph he hk θ
  let n := G.axis
  let hn : ‖n‖ = 1 := G.axis_unit
  let P := tangentProjection n hn
  let h : tangentSubspace n → ℝ := fun u => G.height (u : E)
  let C := graphParameterFactor M
  let c := k * C
  let p (u : tangentSubspace n) := chartPoint z n u (h u)
  have hh : LipschitzWith M h := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm, dist_eq_norm]
    change ‖G.height (u : E) - G.height (v : E)‖ ≤ (M : ℝ) * ‖(u : E) - (v : E)‖
    exact hG.norm_sub_le _ _
  have hp : LipschitzWith C p := chartParameter_lipschitz z n hn hh
  have hpz : p 0 = z := by
    simp [p, chartPoint, h, G.height_zero]
  have hP (u : tangentSubspace n) : P (p u - z) = u :=
    tangentProjection_chartPoint z n hn u (h u)
  have hnear (x y : E) : ‖F x - F y - (x - y)‖ ≤ (k : ℝ) * ‖x - y‖ :=
    ambientHomeomorph_sub_sub_le he hk θ x y
  let b (u : tangentSubspace n) := P (F (p u) - F z) - u
  have hb : LipschitzWith c b := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [dist_eq_norm, dist_eq_norm]
    have hpDiff : P (p u - p v) = u - v := by
      have heq : p u - p v = (p u - z) - (p v - z) := by abel
      rw [heq, map_sub, hP, hP]
    have heq : b u - b v = P (F (p u) - F (p v) - (p u - p v)) := by
      rw [map_sub, hpDiff, map_sub]
      simp only [b, map_sub]
      abel
    rw [heq]
    calc
      _ ≤ ‖F (p u) - F (p v) - (p u - p v)‖ := tangentProjection_norm_le n hn _
      _ ≤ (k : ℝ) * ‖p u - p v‖ := hnear _ _
      _ ≤ (k : ℝ) * ((C : ℝ) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left (hp.norm_sub_le u v) k.coe_nonneg
      _ = _ := by simp only [c, NNReal.coe_mul]; ring
  letI : CompleteSpace (tangentSubspace n) := completeSpace_coe_iff_isComplete.mpr
    (ContinuousLinearMap.isClosed_ker (innerSL ℝ n)).isComplete
  obtain ⟨r, hl, hr, hrLip⟩ := exists_lipschitz_shift_inverse hb hsmall
  have hb0 : b 0 = 0 := by simp [b, hpz]
  have hr0 : r 0 = 0 := by
    have hh0 := hl 0
    change r (0 + b 0) = 0 at hh0
    simpa only [hb0, add_zero] using hh0
  let q (u : tangentSubspace n) := F (p (r u)) - F z
  have hqP (u : tangentSubspace n) : P (q u) = u := by
    have heq : P (F (p (r u)) - F z) = r u + b (r u) := by
      dsimp only [b]
      abel
    change P (F (p (r u)) - F z) = u
    rw [heq]
    exact hr u
  let hNew (x : E) := inner ℝ n (q (P x))
  have hNewLip : LipschitzWith (((1 + k) * C) * (1 - c)⁻¹) hNew := by
    have hF := ambientHomeomorph_shifted_lipschitz he hk θ (F z)
    have hq : LipschitzWith (((1 + k) * C) * (1 - c)⁻¹) q := (hF.comp hp).comp hrLip
    simpa only [hNew, Function.comp_def, one_mul, mul_one] using
      (normalCoord_lipschitz n hn).comp (hq.comp (tangentProjection_lipschitz n hn))
  have hNew0 : hNew 0 = 0 := by simp [hNew, P, q, hr0, hpz]
  let H : BoundaryGraph (F '' Ω) (F z) :=
    { radius := (1 - (k : ℝ)) * G.radius
      radius_pos := mul_pos (sub_pos.mpr hk) G.radius_pos
      axis := n
      axis_unit := hn
      height := hNew
      height_zero := hNew0
      height_continuous := hNewLip.continuous.continuousAt
      mem_iff := by
        intro y hy
        let x := F.symm y
        have hFx : F x = y := F.apply_symm_apply y
        have hyball : ‖y - F z‖ < (1 - (k : ℝ)) * G.radius := by
          simpa only [mem_ball, dist_eq_norm] using hy
        have hlow := lower_norm_of_displacement (hnear x z)
        rw [hFx] at hlow
        have hxball : x ∈ ball z G.radius := by
          rw [mem_ball, dist_eq_norm]
          exact (mul_lt_mul_iff_of_pos_left (sub_pos.mpr (show (k : ℝ) < 1 from hk))).mp
            (hlow.trans_lt hyball)
        have hmem : y ∈ F '' Ω ↔ x ∈ Ω := by
          constructor
          · rintro ⟨w, hw, heq⟩
            exact F.injective (heq.trans hFx.symm) ▸ hw
          · intro hx
            exact ⟨x, hx, hFx⟩
        let u := P (y - F z)
        let a := r u
        let w := p a
        have hdy : y - F w = (y - F z) - (F w - F z) := by abel
        have hdx : x - w = (x - z) - (w - z) := by abel
        have hpv : P (y - F w) = 0 := by
          rw [hdy, map_sub]
          change u - P (q u) = 0
          rw [hqP, sub_self]
        have hpw : P (x - w) = P (x - z) - a := by
          rw [hdx, map_sub, hP]
        let b' := h (P (x - z)) - h a
        have hb' : |b'| ≤ (M : ℝ) * ‖P (x - w)‖ := by
          simpa only [b', hpw, Real.norm_eq_abs] using hh.norm_sub_le (P (x - z)) a
        have hOut : inner ℝ n (y - F w) =
            inner ℝ n (y - F z) - hNew (tangentPart n (y - F z)) := by
          rw [hdy, inner_sub_right]
          change inner ℝ n (y - F z) - inner ℝ n (q u) =
            inner ℝ n (y - F z) - inner ℝ n (q (P (tangentPart n (y - F z))))
          rw [← tangentProjection_coe n hn, tangentProjection_subspace]
        have hIn : inner ℝ n (x - w) - b' =
            inner ℝ n (x - z) - G.height (tangentPart n (x - z)) := by
          rw [hdx, inner_sub_right]
          have hnormal : inner ℝ n (w - z) = h a := normalCoord_chartPoint z n hn a (h a)
          rw [hnormal]
          change inner ℝ n (x - z) - h a - (h (P (x - z)) - h a) =
            inner ℝ n (x - z) - h (P (x - z))
          ring
        have hNear : ‖(y - F w) - (x - w)‖ ≤ (k : ℝ) * ‖x - w‖ := by
          simpa only [hFx] using hnear x w
        have hside := vertical_sign_iff_of_nearIdentity hn hk hsmall hpv hNear hb'
        rw [hOut, hIn, sub_neg, sub_neg] at hside
        exact hmem.trans ((G.mem_iff x hxball).trans hside.symm) }
  exact ⟨H, rfl, rfl, hNewLip⟩

end RitzMain.Geometry
