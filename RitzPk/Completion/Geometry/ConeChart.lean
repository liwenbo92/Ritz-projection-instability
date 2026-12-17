import RitzMain.Realization.AdmissibleRitzBackground
import RitzMain.Realization.BoundaryChartRecentering
import RitzMain.Realization.ConvexCellLevelClassification

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.ConeChart
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric InnerProductSpace
open scoped NNReal Classical

variable {d : ℕ} {U : Set (E d)} {z n : E d} {R : ℝ} {L : ℝ≥0}

/-- On each projected fiber meeting the patch, every frontier point has
the same normal coordinate. Extend that coordinate with no increase in L. -/
theorem exists_height (hn : ‖n‖ = 1)
    (hcone : ∀ x ∈ frontier U, x ∈ ball z R → ∀ y ∈ frontier U, y ∈ ball z R →
      |inner ℝ n (x-y)| ≤ (L : ℝ) * ‖tangentPart n (x-y)‖) :
    ∃ f : E d → ℝ, LipschitzWith L f ∧
      ∀ x ∈ frontier U, x ∈ ball z R → f (tangentPart n (x-z)) = inner ℝ n (x-z) := by
  let T := frontier U ∩ ball z R
  let P := fun x : E d => tangentPart n (x-z)
  let N := fun x : E d => inner ℝ n (x-z)
  have hpair {x y : E d} (hx : x ∈ T) (hy : y ∈ T) :
      dist (N x) (N y) ≤ (L : ℝ) * dist (P x) (P y) := by
    dsimp only [P, N]
    rw [Real.dist_eq, ← inner_sub_right, sub_sub_sub_cancel_right, dist_eq_norm]
    change |inner ℝ n (x-y)| ≤ (L : ℝ) *
      ‖tangentProjection n hn (x-z) - tangentProjection n hn (y-z)‖
    rw [← map_sub, sub_sub_sub_cancel_right]
    exact hcone x hx.1 hx.2 y hy.1 hy.2
  let S := P '' T
  let pick := fun w : E d => if h : ∃ x ∈ T, P x = w then h.choose else z
  have hpick {w : E d} (hw : w ∈ S) : pick w ∈ T ∧ P (pick w) = w := by
    change ∃ x ∈ T, P x = w at hw
    simp only [pick, dif_pos hw]
    exact hw.choose_spec
  have hg : LipschitzOnWith L (fun w => N (pick w)) S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro w hw v hv
    simpa only [(hpick hw).2, (hpick hv).2] using hpair (hpick hw).1 (hpick hv).1
  obtain ⟨f, hf, heq⟩ := hg.extend_real
  refine ⟨f, hf, ?_⟩
  intro x hx hb
  have hxT : x ∈ T := ⟨hx, hb⟩
  have hw : P x ∈ S := mem_image_of_mem P hxT
  have he := hpair (hpick hw).1 hxT
  rw [(hpick hw).2, dist_self, mul_zero] at he
  exact (heq hw).symm.trans (dist_eq_zero.mp (le_antisymm he dist_nonneg))

/-- The sign parameter is -1 on the inward side and +1 on the outward side. -/
def cap (z n : E d) (R : ℝ) (L : ℝ≥0) (σ : ℝ) : Set (E d) :=
  ball z R ∩ {x | (L : ℝ) * ‖tangentPart n (x-z)‖ < σ * inner ℝ n (x-z)}

theorem cap_convex (hn : ‖n‖ = 1) (z : E d) (R : ℝ) (L : ℝ≥0) (σ : ℝ) :
    Convex ℝ (cap z n R L σ) := by
  unfold cap
  apply (convex_ball z R).inter
  intro x hx y hy a b ha hb hab
  simp only [mem_setOf_eq] at hx hy ⊢
  have hsum : a • x + b • y - z = a • (x-z) + b • (y-z) := by
    have hcenter : a • z + b • z = z := by rw [← add_smul, hab, one_smul]
    rw [smul_sub, smul_sub]
    calc
      _ = a • x + b • y - (a • z + b • z) := by rw [hcenter]
      _ = _ := by abel
  have hbound : ‖tangentPart n (a • x + b • y - z)‖ ≤
      a * ‖tangentPart n (x-z)‖ + b * ‖tangentPart n (y-z)‖ := by
    let P := tangentProjection n hn
    change ‖P (a • x + b • y - z)‖ ≤ a * ‖P (x-z)‖ + b * ‖P (y-z)‖
    rw [hsum, map_add, map_smul, map_smul]
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] using
      norm_add_le (a • P (x-z)) (b • P (y-z))
  have hstrict :
      a * ((L : ℝ) * ‖tangentPart n (x-z)‖) + b * ((L : ℝ) * ‖tangentPart n (y-z)‖) <
      a * (σ * inner ℝ n (x-z)) + b * (σ * inner ℝ n (y-z)) := by
    rcases lt_or_eq_of_le ha with h | h
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h)
        (mul_le_mul_of_nonneg_left hy.le hb)
    · have hb' : 0 < b := by linarith only [hab, h]
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le ha)
        (mul_lt_mul_of_pos_left hy hb')
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hbound L.coe_nonneg)
  rw [hsum, inner_add_right, inner_smul_right, inner_smul_right]
  calc
    _ = a * ((L : ℝ) * ‖tangentPart n (x-z)‖) +
        b * ((L : ℝ) * ‖tangentPart n (y-z)‖) := by ring
    _ < _ := hstrict
    _ = _ := by ring

/-- Strict caps miss the entire frontier by comparison with the center.
Use a single witness to decide which of the two alternatives occurs. -/
theorem cap_alternatives (hU : IsOpen U) (hz : z ∈ frontier U) (hn : ‖n‖ = 1)
    (hR : 0 < R)
    (hcone : ∀ x ∈ frontier U, x ∈ ball z R → ∀ y ∈ frontier U, y ∈ ball z R →
      |inner ℝ n (x-y)| ≤ (L : ℝ) * ‖tangentPart n (x-y)‖)
    (σ : ℝ) (hσ : ∀ u : ℝ, σ * u ≤ |u|) :
    cap z n R L σ ⊆ U ∨ Disjoint (cap z n R L σ) (closure U) := by
  apply convex_subset_or_disjoint_closure_of_disjoint_frontier (cap_convex hn z R L σ) hU
  apply Set.disjoint_left.mpr
  intro x hx hxF
  have h := hcone x hxF hx.1 z hz (mem_ball_self hR)
  exact (not_lt_of_ge ((hσ _).trans h)) hx.2

/-- A vertical interval with opposite endpoint memberships hits the frontier. -/
theorem crossing (hU : IsOpen U) (x n : E d) {a b : ℝ} (hab : a ≤ b)
    (ha : x + a • n ∈ U) (hb : x + b • n ∉ U) :
    ∃ t ∈ Icc a b, x + t • n ∈ frontier U := by
  let γ := fun t : ℝ => x + t • n
  have hc : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hF : ¬Disjoint (γ '' Icc a b) (frontier U) := by
    intro hd
    rcases preconnected_subset_or_disjoint_closure_of_disjoint_frontier
        (isPreconnected_Icc.image γ hc.continuousOn) hU hd with hin | hout
    · exact hb (hin (mem_image_of_mem γ (right_mem_Icc.mpr hab)))
    · exact Set.disjoint_left.mp hout (mem_image_of_mem γ (left_mem_Icc.mpr hab))
        (subset_closure ha)
  obtain ⟨_, ⟨t, ht, rfl⟩, hf⟩ := not_disjoint_iff_nonempty_inter.mp hF
  exact ⟨t, ht, hf⟩

theorem shift_coordinates (hn : ‖n‖ = 1) (x z : E d) (t : ℝ) :
    tangentPart n (x + t • n - z) = tangentPart n (x-z) ∧
    inner ℝ n (x + t • n - z) = inner ℝ n (x-z) + t := by
  have hsub : x + t • n - z = (x-z) + t • n := by abel
  rw [hsub]
  constructor
  · rw [← tangentProjection_coe n hn, ← tangentProjection_coe n hn,
      map_add, map_smul, tangentProjection_axis, smul_zero, add_zero]
  · simp [inner_add_right, inner_smul_right, hn]

/-- The whole test interval fits in the secant patch. Its endpoints lie
strictly in the two caps. Neither assertion uses the topology of U. -/
theorem shift_caps (hn : ‖n‖ = 1) (hR : 0 < R) {x : E d}
    (hx : x ∈ ball z (R / (4 * ((L : ℝ) + 1)))) :
    (∀ t ∈ Icc (-(R/2)) (R/2), x + t • n ∈ ball z R) ∧
    x + (-(R/2)) • n ∈ cap z n R L (-1) ∧
    x + (R/2) • n ∈ cap z n R L 1 := by
  rw [mem_ball, dist_eq_norm] at hx
  have hsmall := (lt_div_iff₀ (by positivity : (0:ℝ) < 4 * ((L : ℝ) + 1))).mp hx
  have hnorm : ‖x-z‖ < R/4 := by
    linarith only [hsmall, mul_nonneg L.coe_nonneg (norm_nonneg (x-z))]
  have hbudget : (L:ℝ) * ‖tangentPart n (x-z)‖ + |inner ℝ n (x-z)| < R/2 := by
    linarith only [hR, hsmall, abs_normalCoord_le n hn (x-z),
      mul_le_mul_of_nonneg_left (norm_tangentPart_le hn (x-z)) L.coe_nonneg]
  have hball (t : ℝ) (ht : t ∈ Icc (-(R/2)) (R/2)) : x + t • n ∈ ball z R := by
    have ht' : |t| ≤ R/2 := abs_le.mpr ht
    rw [mem_ball, dist_eq_norm, show x + t • n - z = (x-z) + t • n by abel]
    apply lt_of_le_of_lt (norm_add_le _ _)
    rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
    linarith only [hnorm, hR, ht']
  have horder : -(R/2) ≤ R/2 := by linarith
  refine ⟨hball, ⟨hball _ (left_mem_Icc.mpr horder), ?_⟩,
    ⟨hball _ (right_mem_Icc.mpr horder), ?_⟩⟩
  · simp only [mem_setOf_eq, (shift_coordinates hn x z (-(R/2))).1,
      (shift_coordinates hn x z (-(R/2))).2, neg_one_mul]
    linarith only [hbudget, le_abs_self (inner ℝ n (x-z))]
  · simp only [mem_setOf_eq, (shift_coordinates hn x z (R/2)).1,
      (shift_coordinates hn x z (R/2)).2, one_mul]
    linarith only [hbudget, neg_le_abs (inner ℝ n (x-z))]

/-- A single inward and a single outward witness, possibly off-axis,
suffice. The exterior witness is only required to miss the open set. -/
theorem exists_graph_of_witnesses (hU : IsOpen U) (hz : z ∈ frontier U) (hn : ‖n‖ = 1)
    (hR : 0 < R)
    (hcone : ∀ x ∈ frontier U, x ∈ ball z R → ∀ y ∈ frontier U, y ∈ ball z R →
      |inner ℝ n (x-y)| ≤ (L : ℝ) * ‖tangentPart n (x-y)‖)
    {p q : E d} (hp : p ∈ ball z R) (hq : q ∈ ball z R) (hpi : p ∈ U) (hqo : q ∉ U)
    (hpm : (L : ℝ) * ‖tangentPart n (p-z)‖ < -inner ℝ n (p-z))
    (hqp : (L : ℝ) * ‖tangentPart n (q-z)‖ < inner ℝ n (q-z)) :
    ∃ G : BoundaryGraph U z, G.radius = R / (4 * ((L : ℝ) + 1)) ∧
      G.axis = n ∧ LipschitzWith L G.height := by
  have hin : cap z n R L (-1) ⊆ U := by
    have hpc : p ∈ cap z n R L (-1) := ⟨hp, by simpa only [mem_setOf_eq, neg_one_mul] using hpm⟩
    rcases cap_alternatives hU hz hn hR hcone (-1)
        (fun u => by simpa only [neg_one_mul] using neg_le_abs u) with h | h
    · exact h
    · exact (Set.disjoint_left.mp h hpc (subset_closure hpi)).elim
  have hout : Disjoint (cap z n R L 1) (closure U) := by
    have hqc : q ∈ cap z n R L 1 := ⟨hq, by simpa only [mem_setOf_eq, one_mul] using hqp⟩
    rcases cap_alternatives hU hz hn hR hcone 1
        (fun u => by simpa only [one_mul] using le_abs_self u) with h | h
    · exact (hqo (h hqc)).elim
    · exact h
  obtain ⟨f, hf, heq⟩ := exists_height hn hcone
  have hf0 : f 0 = 0 := by simpa [tangentPart] using heq z hz (mem_ball_self hR)
  have hmem (x : E d) (hx : x ∈ ball z (R / (4 * ((L : ℝ) + 1)))) :
      x ∈ U ↔ inner ℝ n (x-z) < f (tangentPart n (x-z)) := by
    obtain ⟨hball, hminus, hplus⟩ := shift_caps hn hR hx
    have hroot {t : ℝ} (ht : t ∈ Icc (-(R/2)) (R/2)) (htF : x + t • n ∈ frontier U) :
        f (tangentPart n (x-z)) = inner ℝ n (x-z) + t := by
      have h := heq _ htF (hball t ht)
      rwa [(shift_coordinates hn x z t).1, (shift_coordinates hn x z t).2] at h
    constructor
    · intro hxin
      have htop : x + (R/2) • n ∉ U :=
        fun h => Set.disjoint_left.mp hout hplus (subset_closure h)
      obtain ⟨t, ht, htF⟩ := crossing hU x n (half_pos hR).le (by simpa using hxin) htop
      have htpos : 0 < t := by
        rcases lt_or_eq_of_le ht.1 with h | h
        · exact h
        · subst t
          rw [zero_smul, add_zero, hU.frontier_eq] at htF
          exact (htF.2 hxin).elim
      rw [hroot (t := t) ⟨by linarith only [htpos, hR], ht.2⟩ htF]
      exact lt_add_of_pos_right _ htpos
    · intro hlt
      by_contra hxout
      obtain ⟨t, ht, htF⟩ := crossing hU x n (neg_nonpos.mpr (half_pos hR).le)
        (hin hminus) (by simpa using hxout)
      rw [hroot ⟨ht.1, (ht.2.trans (half_pos hR).le)⟩ htF] at hlt
      linarith only [ht.2, hlt]
  let G : BoundaryGraph U z :=
    { radius := R / (4 * ((L : ℝ) + 1))
      radius_pos := by positivity
      axis := n
      axis_unit := hn
      height := f
      height_zero := hf0
      height_continuous := hf.continuous.continuousAt
      mem_iff := hmem }
  exact ⟨G, rfl, rfl, hf⟩

/-- Axis version. Only the pair of samples at distance R/2 is needed. -/
theorem exists_graph (hU : IsOpen U) (hz : z ∈ frontier U) (hn : ‖n‖ = 1)
    (hR : 0 < R)
    (hcone : ∀ x ∈ frontier U, x ∈ ball z R → ∀ y ∈ frontier U, y ∈ ball z R →
      |inner ℝ n (x-y)| ≤ (L : ℝ) * ‖tangentPart n (x-y)‖)
    (hside : ∀ t : ℝ, 0 < t → t < R → z - t • n ∈ U ∧ z + t • n ∉ closure U) :
    ∃ G : BoundaryGraph U z, G.radius = R / (4 * ((L : ℝ) + 1)) ∧
      G.axis = n ∧ LipschitzWith L G.height := by
  obtain ⟨hi, ho⟩ := hside (R/2) (half_pos hR) (half_lt_self hR)
  obtain ⟨_, hminus, hplus⟩ := shift_caps (L := L) (z := z) (x := z) hn hR
    (mem_ball_self (by positivity))
  apply exists_graph_of_witnesses hU hz hn hR hcone hminus.1 hplus.1
  · simpa only [neg_smul, sub_eq_add_neg] using hi
  · exact fun h => ho (subset_closure h)
  · simpa only [mem_setOf_eq, neg_one_mul] using hminus.2
  · simpa only [mem_setOf_eq, one_mul] using hplus.2

end RitzPk.Completion.Geometry.ConeChart
