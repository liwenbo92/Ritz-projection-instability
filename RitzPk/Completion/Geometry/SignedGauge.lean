import RitzPk.Completion.Geometry.RoughGauge

/-!
# Signed distance increases along a buffered chart axis

Two evaluations on the same side use one nearest boundary point.
Its translate carries a whole ball on the desired side. When the
segment crosses the boundary, compare the two chart defects directly.
The proof uses no differentiability of the distance or of the graph.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.P18
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {z : E d}

theorem signed_inside {x : E d} (hx : x ∈ (Ω : Set (E d))) :
    signed Ω x = -infDist x (Ω : Set (E d))ᶜ := by
  rw [signed,infDist_zero_of_mem hx,zero_sub]

theorem signed_outside {x : E d} (hx : x ∉ (Ω : Set (E d))) :
    signed Ω x = infDist x (Ω : Set (E d)) := by
  have hc : x ∈ (Ω : Set (E d))ᶜ := hx
  rw [signed,infDist_zero_of_mem hc,sub_zero]

/-- Use the complement as the starting set when x is exterior.
The two nonemptiness hypotheses prevent the convention for the distance
to the empty set from changing the meaning of the signed distance. -/
theorem signed_small_near (hne : (Ω : Set (E d)).Nonempty)
    (hco : ((Ω : Set (E d))ᶜ).Nonempty) (x : E d) :
    ∃ z ∈ frontier (Ω : Set (E d)), dist x z ≤ |signed Ω x| := by
  by_cases hx : x ∈ (Ω : Set (E d))
  · have hproper : (Ω : Set (E d)) ≠ univ := by
      obtain ⟨y,hy⟩ := hco
      intro he
      exact hy (he.symm ▸ mem_univ y)
    obtain ⟨p,hp,hd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hproper
    refine ⟨p,hp,?_⟩
    rw [signed_inside hx,abs_neg,abs_of_nonneg infDist_nonneg]
    exact hd.ge
  · have hproper : (Ω : Set (E d))ᶜ ≠ univ := by
      obtain ⟨y,hy⟩ := hne
      intro he
      have hy' : y ∈ (Ω : Set (E d))ᶜ := he.symm ▸ mem_univ y
      exact hy' hy
    have hx' : x ∈ (Ω : Set (E d))ᶜ := hx
    obtain ⟨p,hp,hd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx' hproper
    rw [frontier_compl] at hp
    rw [compl_compl] at hd
    refine ⟨p,hp,?_⟩
    rw [signed_outside hx,abs_of_nonneg infDist_nonneg]
    exact hd.ge

theorem signed_datum (Ω : TopologicalSpace.Opens (E d))
    (hne : (Ω : Set (E d)).Nonempty) (hco : ((Ω : Set (E d))ᶜ).Nonempty) :
    LipschitzWith 2 (signed Ω) ∧
    (∀ x, x ∈ (Ω : Set (E d)) ↔ signed Ω x < 0) ∧
    (∀ x, x ∈ frontier (Ω : Set (E d)) ↔ signed Ω x = 0) := by
  refine ⟨?_,?_,?_⟩
  · have hl := (lipschitz_infDist_pt (Ω : Set (E d))).sub
      (lipschitz_infDist_pt (Ω : Set (E d))ᶜ)
    rw [show (1 : ℝ≥0) + 1 = 2 by norm_num] at hl
    exact hl
  · intro x
    constructor
    · intro hx
      rw [signed_inside hx]
      exact neg_neg_of_pos ((Ω.isOpen.isClosed_compl.notMem_iff_infDist_pos hco).mp
        (fun h => h hx))
    · intro h
      by_contra hx
      rw [signed_outside hx] at h
      exact (not_lt_of_ge infDist_nonneg) h
  · intro x
    constructor
    · intro hx
      rw [Ω.isOpen.frontier_eq] at hx
      have hz : closure (Ω : Set (E d)) ⊆ {w | infDist w (Ω : Set (E d)) = 0} :=
        closure_minimal (fun _ hw => infDist_zero_of_mem hw)
          (isClosed_eq (continuous_infDist_pt _) continuous_const)
      rw [signed_outside hx.2]
      exact hz hx.1
    · intro h
      obtain ⟨p,hp,hd⟩ := signed_small_near hne hco x
      rw [h,abs_zero] at hd
      exact (dist_eq_zero.mp (le_antisymm hd dist_nonneg)).symm ▸ hp

/-- A closed ball in S consumes its full radius in the distance
comparison with a point outside S. Move from the center toward x. -/
private theorem closed_ball_cost {S : Set (E d)} {x q : E d} {r : ℝ}
    (hr : 0 ≤ r) (hx : x ∉ S) (hb : closedBall q r ⊆ S) :
    infDist x S + r ≤ dist x q := by
  have hlt : r < dist x q := lt_of_not_ge (fun h => hx (hb (mem_closedBall.mpr h)))
  have hd := hr.trans_lt hlt
  let a := r / dist x q
  have ha : 0 ≤ a := div_nonneg hr hd.le
  have ha' : a ≤ 1 := (div_le_one hd).mpr hlt.le
  have hm : a * dist x q = r := div_mul_cancel₀ _ hd.ne'
  let w := q + a • (x-q)
  have hw : dist w q = r := by
    rw [dist_eq_norm,show w-q = a • (x-q) by unfold w; abel,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,← dist_eq_norm,hm]
  have hdx : dist x w = dist x q - r := by
    have he : x-w = (1-a) • (x-q) := by
      unfold w
      rw [sub_smul,one_smul]
      abel
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ha'),← dist_eq_norm,sub_mul,one_mul,hm]
  have hwS := hb (mem_closedBall.mpr hw.le)
  have hi : infDist x S ≤ dist x w := infDist_le_dist_of_mem hwS
  linarith only [hi,hdx]

/-- Shorter translations than in chart_cone_defect allow a larger
starting patch, needed for boundary points nearest to the two ends. -/
private theorem short_shift_defect (G : BoundaryGraph (Ω : Set (E d)) z)
    {M : ℝ≥0} (hG : LipschitzWith M G.height) {p : E d}
    (hp : p ∈ frontier (Ω : Set (E d))) (hpz : dist p z ≤ 3*G.radius/4)
    (a : ℝ) (ha : |a| ≤ G.radius/16) {w : E d}
    (hw : w ∈ closedBall (p+a • G.axis) (coneAperture M*|a|)) :
    w ∈ ball z G.radius ∧ |chartDefect G w - a| ≤ |a|/2 := by
  have hpb : p ∈ ball z G.radius := mem_ball.mpr (by linarith [G.radius_pos])
  have hdef : chartDefect G (p+a • G.axis) = a := by
    rw [chartDefect_shift,chartDefect_frontier G hG hp hpb,zero_add]
  have hd : dist (p+a • G.axis) p = |a| := by
    rw [dist_eq_norm,show p+a • G.axis-p = a • G.axis by abel,
      norm_smul,Real.norm_eq_abs,G.axis_unit,mul_one]
  have hw' := mem_closedBall.mp hw
  have hcost : coneAperture M * |a| ≤ |a| :=
    mul_le_of_le_one_left (abs_nonneg a) (coneAperture_le_one M)
  have hwb : w ∈ ball z G.radius := by
    apply mem_ball.mpr
    linarith [G.radius_pos,dist_triangle w (p+a • G.axis) z,dist_triangle (p+a • G.axis) p z]
  refine ⟨hwb,?_⟩
  have hL := (chartDefect_lipschitz G hG).dist_le_mul w (p+a • G.axis)
  rw [Real.dist_eq,hdef,NNReal.coe_add,NNReal.coe_one] at hL
  calc
    |chartDefect G w - a| ≤ ((M:ℝ)+1)*dist w (p+a • G.axis) := hL
    _ ≤ ((M:ℝ)+1)*(coneAperture M*|a|) := mul_le_mul_of_nonneg_left hw' (by positivity)
    _ = |a|/2 := by rw [← mul_assoc,coneAperture_mul]; ring

private theorem defect_vs_signed (G : BoundaryGraph (Ω : Set (E d)) z)
    {M : ℝ≥0} (hG : LipschitzWith M G.height) {x p : E d}
    (hp : p ∈ frontier (Ω : Set (E d))) (hpz : dist p z ≤ 3*G.radius/4)
    (hd : dist x p ≤ |signed Ω x|) :
    |chartDefect G x| ≤ ((M:ℝ)+1)*|signed Ω x| := by
  have hpb : p ∈ ball z G.radius := mem_ball.mpr (by linarith [G.radius_pos])
  have hL := (chartDefect_lipschitz G hG).dist_le_mul x p
  rw [Real.dist_eq,chartDefect_frontier G hG hp hpb,sub_zero,NNReal.coe_add,NNReal.coe_one] at hL
  exact hL.trans (mul_le_mul_of_nonneg_left hd (by positivity))

/-- The bound on the signed distance ensures the nearest points are
still controlled by this chart even when other components are present. -/
theorem signed_increase (G : BoundaryGraph (Ω : Set (E d)) z)
    {M : ℝ≥0} (hG : LipschitzWith M G.height) (x : E d) (hx : dist x z ≤ G.radius/2)
    (hsmall : |signed Ω x| ≤ G.radius/16) (t : ℝ) (ht : 0 ≤ t) (hs : t ≤ G.radius/16) :
    coneAperture M * t ≤ signed Ω (x + t • G.axis) - signed Ω x := by
  rcases ht.eq_or_lt with ht₀ | ht'
  · subst t
    simp
  have hz : z ∈ frontier (Ω : Set (E d)) := by
    apply (G.frontier_iff_eq Ω.isOpen hG (mem_ball_self G.radius_pos)).mpr
    simp [tangentPart,G.height_zero]
  rw [Ω.isOpen.frontier_eq] at hz
  have hne : (Ω : Set (E d)).Nonempty := by
    by_contra he
    have h := hz.1
    rw [Set.not_nonempty_iff_eq_empty.mp he,closure_empty] at h
    simp at h
  have hco : ((Ω : Set (E d))ᶜ).Nonempty := ⟨z,hz.2⟩
  obtain ⟨hl,hside,_⟩ := signed_datum Ω hne hco
  let y := x+t • G.axis
  change coneAperture M * t ≤ signed Ω y - signed Ω x
  have hd : dist y x = t := by
    rw [dist_eq_norm,show y-x = t • G.axis by unfold y; abel,
      norm_smul,Real.norm_eq_abs,abs_of_pos ht',G.axis_unit,mul_one]
  have hy : dist y z ≤ G.radius/2 + t := by linarith [dist_triangle y x z]
  have hsmall' : |signed Ω y| ≤ G.radius/16 + 2*t := by
    have h := hl.dist_le_mul y x
    rw [Real.dist_eq,NNReal.coe_ofNat,hd] at h
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2,
      (abs_le.mp hsmall).1,(abs_le.mp hsmall).2]
  obtain ⟨p,hp,hpx⟩ := signed_small_near hne hco x
  obtain ⟨q,hq,hqy⟩ := signed_small_near hne hco y
  have hpz : dist p z ≤ 3*G.radius/4 := by
    have h := dist_triangle p x z
    rw [dist_comm p x] at h
    linarith [G.radius_pos]
  have hqz : dist q z ≤ 3*G.radius/4 := by
    have h := dist_triangle q y z
    rw [dist_comm q y] at h
    linarith
  have hshift : chartDefect G y = chartDefect G x + t := chartDefect_shift G x t
  have hr : 0 ≤ coneAperture M * t := mul_nonneg (coneAperture_pos M).le ht'.le
  by_cases hi : x ∈ (Ω : Set (E d))
  · have hneg := (hside x).mp hi
    by_cases hj : y ∈ (Ω : Set (E d))
    · have hb : closedBall (p+t • G.axis) (coneAperture M*t) ⊆ (Ω : Set (E d))ᶜ := by
        intro w hw
        obtain ⟨hwz,hdef⟩ := short_shift_defect G hG hp hpz t
          (by rw [abs_of_pos ht']; exact hs) (w := w) (by rw [abs_of_pos ht']; exact hw)
        rw [abs_of_pos ht'] at hdef
        intro hwin
        have hwneg : chartDefect G w < 0 := sub_neg.mpr ((G.mem_iff w hwz).mp hwin)
        linarith [(abs_le.mp hdef).1]
      have hcost := closed_ball_cost hr (show y ∉ (Ω : Set (E d))ᶜ from fun h => h hj) hb
      have he : dist y (p+t • G.axis) = dist x p := by
        rw [dist_eq_norm,dist_eq_norm]
        congr 1
        unfold y
        abel
      rw [he] at hcost
      rw [abs_of_neg hneg] at hpx
      rw [signed_inside hj]
      linarith only [hcost,hpx]
    · have hpos : 0 ≤ signed Ω y := le_of_not_gt (fun h => hj ((hside y).mpr h))
      have ha := defect_vs_signed G hG hp hpz hpx
      have hb := defect_vs_signed G hG hq hqz hqy
      rw [abs_of_neg hneg,mul_neg] at ha
      rw [abs_of_nonneg hpos] at hb
      have hu : t ≤ ((M:ℝ)+1)*(signed Ω y - signed Ω x) := by
        rw [mul_sub]
        linarith only [hshift,(abs_le.mp ha).1,(abs_le.mp hb).2]
      calc
        coneAperture M * t ≤ coneAperture M * (((M:ℝ)+1)*(signed Ω y - signed Ω x)) :=
          mul_le_mul_of_nonneg_left hu (coneAperture_pos M).le
        _ = 1/2 * (signed Ω y - signed Ω x) := by
          rw [← mul_assoc,mul_comm (coneAperture M),coneAperture_mul]
        _ ≤ signed Ω y - signed Ω x := by linarith
  · have hxz : x ∈ ball z G.radius := mem_ball.mpr (by linarith [G.radius_pos])
    have hyz : y ∈ ball z G.radius := mem_ball.mpr (by linarith [G.radius_pos])
    have hxn : 0 ≤ chartDefect G x :=
      le_of_not_gt (fun h => hi ((G.mem_iff x hxz).mpr (sub_neg.mp h)))
    have hj : y ∉ (Ω : Set (E d)) := by
      intro h
      have hn : chartDefect G y < 0 := sub_neg.mpr ((G.mem_iff y hyz).mp h)
      linarith
    have hb : closedBall (q-t • G.axis) (coneAperture M*t) ⊆ (Ω : Set (E d)) := by
      intro w hw
      have hw' : w ∈ closedBall (q+(-t) • G.axis) (coneAperture M*|-t|) := by
        simpa only [abs_neg,abs_of_pos ht',neg_smul,sub_eq_add_neg] using hw
      obtain ⟨hwz,hdef⟩ := short_shift_defect G hG hq hqz (-t)
        (by rw [abs_neg,abs_of_pos ht']; exact hs) hw'
      rw [abs_neg,abs_of_pos ht'] at hdef
      apply (G.mem_iff w hwz).mpr
      apply sub_neg.mp
      change chartDefect G w < 0
      linarith [(abs_le.mp hdef).2]
    have hcost := closed_ball_cost hr hi hb
    have he : dist x (q-t • G.axis) = dist y q := by
      rw [dist_eq_norm,dist_eq_norm]
      congr 1
      unfold y
      abel
    rw [he] at hcost
    rw [abs_of_nonneg (le_of_not_gt (fun h => hj ((hside y).mpr h)))] at hqy
    rw [signed_outside hi]
    linarith only [hcost,hqy]

end RitzPk.Completion.Geometry.P18
