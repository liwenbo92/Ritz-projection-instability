import RitzPk.Completion.Core.ExactBestErrorSelection
import RitzPk.Completion.Core.ExactHeightSchedule
import RitzPk.Completion.Geometry.ExactHeightGap
import RitzPk.Completion.Public.FlowContracts
import RitzPk.Completion.Geometry.HeightBestSelection
import RitzPk.Completion.Geometry.HeightSurplusTail

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzPk.Completion.Geometry Set Filter Metric
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The estimate controls the literal best error, hence the literal
interpolation error and surplus at exponent one. Summability follows
without comparing a surplus tail to an irregular best-error clock. -/
theorem height_surplus_summable_of_height_bound (hd : 0 < d)
    (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (C : ℝ) (hC : 0 < C)
    (hupper : ∀ m, Q.bestWithSafety P.height m ≤ C*heightScale m) :
    Summable (Q.surplus P.height) := by
  have hb : ContinuousOn P.height (frontier (P.proxy : Set (E d))) :=
    P.heightLipschitz.continuousOn
  have hbest : Q.PowerRate (Q.bestError P.height) 1 := by
    refine ⟨C, hC, ?_⟩
    intro m
    have hsafe : Q.bestError P.height m ≤ Q.bestWithSafety P.height m :=
      le_add_of_nonneg_right (sq_nonneg _)
    simpa only [Real.rpow_one] using hsafe.trans (hupper m)
  have hrates := Q.power_rate_equivalence P.proxyBounded P.proxyNonempty hd
    P.height hb 1 (by norm_num)
  exact Q.surplus_summable_of_power_rate P.height 1 (by norm_num)
    (hrates.2.mp (hrates.1.mp hbest))

/-- Quantitative whole-domain clearance before a secant perturbation.
The bound on the cylinder only uses the fixed lower metric estimate.
The closure step takes place in ambient distance to the complement. -/
theorem FixedFlowHeight.subgraph_clearance (P : FixedFlowHeight Ω) (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ ∀ h : E d → ℝ, ∀ δ : ℝ, 0 < δ →
      (∀ z ∈ frontier (P.proxy : Set (E d)), h z ≤ P.height z - δ) →
      ∀ x ∈ closure (P.subgraph h),
        min r (δ/((1+(P.heightLip:ℝ))*P.metricConstant)) ≤
          infDist x (Ω : Set (E d))ᶜ := by
  have hbase := bounded_open_frontier_nonempty hd P.proxy P.proxyBounded P.proxyNonempty
  have hf : (frontier (Ω : Set (E d))).Nonempty := by
    rw [P.boundary_eq]
    exact hbase.image _
  have hcore : closure (P.core : Set (E d)) ⊆ (Ω : Set (E d)) := by
    rw [P.domain_eq]
    exact subset_union_left
  obtain ⟨r,hr,hr'⟩ := compact_uniform_clearance hf _ P.coreCompact hcore
  refine ⟨r,hr,?_⟩
  intro h δ hδ hgap
  let m := min r (δ/((1+(P.heightLip:ℝ))*P.metricConstant))
  have hc : IsClosed {x | m ≤ infDist x (Ω : Set (E d))ᶜ} :=
    isClosed_le continuous_const (continuous_infDist_pt _)
  change closure (P.subgraph h) ⊆ {x | m ≤ infDist x (Ω : Set (E d))ᶜ}
  apply closure_minimal _ hc
  intro x hx
  change m ≤ infDist x (Ω : Set (E d))ᶜ
  rcases hx with hx | ⟨y,⟨hy,hl,hu⟩,rfl⟩
  · rw [← interior_frontier_infDist_eq_compl hf (hcore hx)]
    exact (min_le_left _ _).trans (hr' hx).2.le
  · have hgap' := hu.trans_le (hgap y.1 hy)
    have hlt : y.2 < P.height y.1 := by linarith
    have hin : P.flow y ∈ (Ω : Set (E d)) := by
      rw [P.domain_eq]
      exact Or.inr ⟨y,⟨hy,hl,hlt⟩,rfl⟩
    have hrange : ∀ z ∈ frontier (P.proxy : Set (E d)), P.height z ∈ Icc (-P.a) P.R := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := P.heightRange z hz
      exact ⟨by linarith [P.a_pos,P.lower_pos],h₂.trans P.upper_R.le⟩
    rw [← interior_frontier_infDist_eq_compl hf hin,P.boundary_eq]
    exact (min_le_right _ _).trans (height_gap_distance (a := P.a) (R := P.R) (F := P.flow) hbase P.metricConstant_pos
      (fun x hx z hz => (P.metric x hx z hz).1) P.heightLipschitz hrange
      (y := y) ⟨hy,hl.le,hlt.le.trans (hrange _ hy).2⟩ hgap'.le)

/-- Move the earlier set forward and pull it back through the later
secant. Both displacement costs are necessary. -/
theorem strict_secant_inclusion (U V : Set (E d)) (e f : E d ≃ₜ E d)
    {a b : ℝ} (he : ∀ x, dist (e x) x ≤ a) (hf : ∀ x, dist (f x) x ≤ b)
    (hgap : ∀ x ∈ closure U, a+b < infDist x Vᶜ) :
    closure (e '' U) ⊆ f '' V := by
  rw [← e.image_closure]
  rintro _ ⟨x,hx,rfl⟩
  let y := f.symm (e x)
  have heq : f y = e x := f.apply_symm_apply _
  refine ⟨y,?_,heq⟩
  by_contra hn
  have hdist : dist x y ≤ a+b := by
    have h₁ : dist x (e x) ≤ a := by rw [dist_comm]; exact he x
    have h₂ : dist (e x) y ≤ b := by simpa only [heq] using hf y
    exact (dist_triangle x (e x) y).trans (add_le_add h₁ h₂)
  exact (hgap x hx).not_ge ((infDist_le_dist_of_mem (show y ∈ Vᶜ from hn)).trans hdist)

/-- The true nodal surplus is summable for this particular Lipschitz
height, using the full boundary approximation infimum. -/
theorem FixedFlowHeight.summable_surplus (P : FixedFlowHeight Ω)
    (hd : 0 < d) (Q : SurfaceP1Hierarchy P.proxy) : Summable (Q.surplus P.height) := by
  have hC : 0 < (P.heightLip:ℝ)*Q.b+1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg P.heightLip.coe_nonneg Q.b_pos.le) zero_lt_one
  exact height_surplus_summable_of_height_bound hd P Q _ hC
    (Q.bestWithSafety_lipschitz P.height P.heightLipschitz)

/-- The two-displacement clearance required on the whole intermediate
domain follows from a vertical gap and the fixed compact core. -/
theorem FixedFlowHeight.eventual_secant_clearance (P : FixedFlowHeight Ω) (hd : 0 < d)
    (h : ℕ → E d → ℝ) {A C : ℝ} (hA : 0 < A)
    (hmargin : 2*C*((1+(P.heightLip:ℝ))*P.metricConstant) < A)
    (hgap : ∀ m, ∀ z ∈ frontier (P.proxy : Set (E d)),
      A*(heightScale m)^2 ≤ P.height z - h m z) :
    ∀ᶠ m in atTop, ∀ x ∈ closure (P.subgraph (h m)),
      2*C*(heightScale m)^2 < infDist x (Ω : Set (E d))ᶜ := by
  obtain ⟨r,hr,hc⟩ := P.subgraph_clearance hd
  have ht : Tendsto (fun m => 2*C*(heightScale m)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] using
      (heightScale_tendsto_zero.pow 2).const_mul (2*C)
  filter_upwards [ht.eventually (gt_mem_nhds hr)] with m hm
  intro x hx
  have hs := sq_pos_of_pos (heightScale_pos m)
  apply lt_of_lt_of_le _ (hc (h m) _ (mul_pos hA hs)
    (fun z hz => by linarith only [hgap m z hz]) x hx)
  apply lt_min hm
  apply (lt_div_iff₀ (mul_pos (add_pos_of_pos_of_nonneg zero_lt_one P.heightLip.coe_nonneg)
    P.metricConstant_pos)).mpr
  rw [mul_right_comm]
  exact mul_lt_mul_of_pos_right hmargin hs

theorem FixedFlowHeight.surplus_secant_clearance (P : FixedFlowHeight Ω) (hd : 0 < d)
    (Q : SurfaceP1Hierarchy P.proxy) {A C : ℝ} (hA : 0 < A)
    (hmargin : 2*C*((1+(P.heightLip:ℝ))*P.metricConstant) < A) :
    ∀ᶠ m in atTop, ∀ x ∈ closure (P.subgraph (Q.surplusShiftedHeight P.height A m)),
      2*C*(heightScale m)^2 < infDist x (Ω : Set (E d))ᶜ := by
  apply P.eventual_secant_clearance hd _ hA hmargin
  intro m z hz
  have htail := Q.surplusTail_nonneg P.height m
  exact (le_add_of_nonneg_left htail).trans (Q.surplusShiftedHeight_gap
    P.proxyBounded P.height P.heightLipschitz.continuousOn (P.summable_surplus hd Q) A m z hz).1

open scoped NNReal BigOperators

namespace FixedFlowHeight
variable (P : FixedFlowHeight Ω)

/-- Earlier and later perturbed domains. At a putative exterior point
inside Ω, the later height is tested at its own base point. This makes
the strict margin independent of the point approaching the closure. -/
theorem secant_step (hd : 0 < d) :
    ∃ r : ℝ, 0 < r ∧ ∀ (u v : E d → ℝ) (L : ℝ≥0) (e f : E d ≃ₜ E d)
      (a b : ℝ), a+b < r →
      (∀ x, dist (e x) x ≤ a) → (∀ x, dist (f x) x ≤ b) →
      (∀ x ∈ closure (P.subgraph u), a+b < infDist x (Ω : Set (E d))ᶜ) →
      (∀ p ∈ frontier (P.proxy : Set (E d)), u p ≤ P.upper ∧ 0 ≤ v p) →
      LipschitzOnWith L u (frontier (P.proxy : Set (E d))) →
      (∀ p ∈ frontier (P.proxy : Set (E d)),
        a+b < (1/((1+(L:ℝ))*P.metricConstant))*(v p-u p)) →
      closure (e '' P.subgraph u) ⊆ f '' P.subgraph v := by
  have hbase := bounded_open_frontier_nonempty hd P.proxy P.proxyBounded P.proxyNonempty
  obtain ⟨r,hr,hcore⟩ := compact_uniform_clearance hbase _ P.coreCompact P.coreInside
  refine ⟨r,hr,?_⟩
  intro u v L e f a b hcost he hf hclr hrange hu hgap
  have hproxy : (P.proxy : Set (E d)) ⊆ P.subgraph v := by
    intro z hz
    rw [P.proxy_eq] at hz
    rcases hz with hz | ⟨w,⟨hw,h₁,h₂⟩,rfl⟩
    · exact Or.inl hz
    · exact Or.inr ⟨w,⟨hw,h₁,h₂.trans_le (hrange _ hw).2⟩,rfl⟩
  rw [← e.image_closure]
  rintro _ ⟨x,hx,rfl⟩
  let z := f.symm (e x)
  have hz : f z = e x := f.apply_symm_apply _
  have hd₀ : dist x z ≤ a+b := by
    have h₁ : dist x (e x) ≤ a := by rw [dist_comm]; exact he x
    have h₂ : dist (e x) z ≤ b := by simpa only [hz] using hf z
    exact (dist_triangle x (e x) z).trans (add_le_add h₁ h₂)
  refine ⟨z,?_,hz⟩
  by_contra hout
  have hzΩ : z ∈ (Ω : Set (E d)) := by
    by_contra hn
    exact (hclr x hx).not_ge ((infDist_le_dist_of_mem
      (show z ∈ (Ω : Set (E d))ᶜ from hn)).trans hd₀)
  have hnproxy : z ∉ (P.proxy : Set (E d)) := fun hz' => hout (hproxy hz')
  rw [P.domain_eq] at hzΩ
  rcases hzΩ with hcore' | ⟨w,⟨hw,hw₁,hw₂⟩,hwz⟩
  · exact hout (Or.inl hcore')
  have hv : v w.1 ≤ w.2 := by
    apply le_of_not_gt
    intro h
    exact hout (Or.inr ⟨w,⟨hw,hw₁,h⟩,hwz⟩)
  let M := (1+(L:ℝ))*P.metricConstant
  have hM : 0 < M := mul_pos (add_pos_of_pos_of_nonneg zero_lt_one L.coe_nonneg)
    P.metricConstant_pos
  let t := min r ((v w.1-u w.1)/M)
  have ht : a+b < t := lt_min hcost (by
    simpa only [one_div,div_eq_mul_inv,one_mul,mul_one,mul_comm,M] using hgap w.1 hw)
  have hclosed : IsClosed {y | t ≤ dist y z} :=
    isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hsub : P.subgraph u ⊆ {y | t ≤ dist y z} := by
    intro y hy
    change t ≤ dist y z
    rcases hy with hy | ⟨q,⟨hq,hq₁,hq₂⟩,rfl⟩
    · have hc := (hcore hy).2
      rw [interior_frontier_infDist_eq_compl hbase (P.coreInside hy)] at hc
      exact (min_le_left _ _).trans (hc.le.trans
        (infDist_le_dist_of_mem (show z ∈ (P.proxy : Set (E d))ᶜ from hnproxy)))
    · apply (min_le_right _ _).trans
      have hp : dist q.1 w.1 ≤ dist q w := by rw [Prod.dist_eq]; exact le_max_left _ _
      have hs : w.2-q.2 ≤ dist q w := by
        rw [Prod.dist_eq]
        apply le_trans _ (le_max_right _ _)
        rw [dist_comm,Real.dist_eq]
        exact le_abs_self _
      have hdiff := (hu.dist_le_mul q.1 hq w.1 hw).trans
        (mul_le_mul_of_nonneg_left hp L.coe_nonneg)
      rw [Real.dist_eq] at hdiff
      have hval : v w.1-u w.1 ≤ (1+(L:ℝ))*dist q w := by
        rw [add_mul,one_mul]
        linarith only [hv,hq₂,hs,(le_abs_self _).trans hdiff]
      have hlow := (P.metric q ⟨hq,hq₁.le,
        (hq₂.le.trans (hrange q.1 hq).1).trans P.upper_R.le⟩
        w ⟨hw,hw₁.le,(hw₂.le.trans (P.heightRange w.1 hw).2).trans P.upper_R.le⟩).1
      rw [hwz] at hlow
      apply (div_le_iff₀ hM).mpr
      exact hval.trans ((mul_le_mul_of_nonneg_left
        ((div_le_iff₀ P.metricConstant_pos).mp hlow)
        (add_nonneg zero_le_one L.coe_nonneg)).trans_eq (by unfold M; ring))
  exact ht.not_ge ((show t ≤ dist x z from closure_minimal hsub hclosed hx).trans hd₀)

theorem surplusTail_small (hd : 0 < d) (Q : SurfaceP1Hierarchy P.proxy) :
    Tendsto (Q.surplusTail P.height) atTop (𝓝 0) := by
  have hs := P.summable_surplus hd Q
  have he : Q.surplusTail P.height = fun m =>
      (∑' n, Q.surplus P.height n) - ∑ n ∈ Finset.range m, Q.surplus P.height n := by
    funext m
    have hh := Summable.sum_add_tsum_nat_add m hs
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    simpa only [SurfaceP1Hierarchy.surplusTail,Nat.add_comm] using hh
  rw [he]
  have hconst : Tendsto (fun _ : ℕ => ∑' n, Q.surplus P.height n)
      atTop (𝓝 (∑' n, Q.surplus P.height n)) := tendsto_const_nhds
  simpa only [sub_self] using hconst.sub hs.hasSum.tendsto_sum_nat

theorem surplus_range (hd : 0 < d) (Q : SurfaceP1Hierarchy P.proxy)
    {A : ℝ} (hA : 0 < A) :
    ∀ᶠ m in atTop, ∀ p ∈ frontier (P.proxy : Set (E d)),
      0 < Q.surplusShiftedHeight P.height A m p ∧
        Q.surplusShiftedHeight P.height A m p ≤ P.upper := by
  have hs := P.summable_surplus hd Q
  have ht := P.surplusTail_small hd Q
  have hlim : Tendsto (fun m => 3*Q.surplusTail P.height m + A*(heightScale m)^2)
      atTop (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero] using
      (ht.const_mul 3).add ((heightScale_tendsto_zero.pow 2).const_mul A)
  filter_upwards [hlim.eventually (gt_mem_nhds P.lower_pos)] with m hm
  intro p hp
  obtain ⟨h₁,h₂⟩ := Q.surplusShiftedHeight_gap P.proxyBounded P.height
    P.heightLipschitz.continuousOn hs A m p hp
  have hsmall : 3*Q.surplusTail P.height m + A*(heightScale m)^2 < P.lower := hm
  have hpos := add_nonneg (Q.surplusTail_nonneg P.height m)
    (mul_nonneg hA.le (sq_nonneg (heightScale m)))
  exact ⟨by linarith [(P.heightRange p hp).1],by linarith [(P.heightRange p hp).2]⟩

/-- The displacement test for consecutive members of any strictly
increasing height subsequence. The maps are only needed on the late
levels where the fitted construction has succeeded. -/
theorem eventual_step (hd : 0 < d) (u : ℕ → E d → ℝ) (m : ℕ → ℕ)
    (hm : StrictMono m) (L : ℝ≥0) {C : ℝ} (hC : 0 ≤ C)
    (hrange : ∀ᶠ i in atTop, ∀ p ∈ frontier (P.proxy : Set (E d)),
      0 < u i p ∧ u i p ≤ P.upper)
    (hclear : ∀ᶠ i in atTop, ∀ x ∈ closure (P.subgraph (u i)),
      2*C*(heightScale i)^2 < infDist x (Ω : Set (E d))ᶜ)
    (hpay : ∀ j, ∀ p ∈ frontier (P.proxy : Set (E d)),
      C*((heightScale (m j))^2+(heightScale (m (j+1)))^2) <
        (1/((1+(L:ℝ))*P.metricConstant))*(u (m (j+1)) p-u (m j) p)) :
    ∀ᶠ j in atTop, LipschitzOnWith L (u (m j)) (frontier (P.proxy : Set (E d))) →
      ∀ e f : E d ≃ₜ E d,
        (∀ x, dist (e x) x ≤ C*(heightScale (m j))^2) →
        (∀ x, dist (f x) x ≤ C*(heightScale (m (j+1)))^2) →
        closure (e '' P.subgraph (u (m j))) ⊆ f '' P.subgraph (u (m (j+1))) := by
  obtain ⟨r,hr,hstep⟩ := P.secant_step hd
  have hlim : Tendsto (fun i => 2*C*(heightScale i)^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] using
      (heightScale_tendsto_zero.pow 2).const_mul (2*C)
  have hj := hm.tendsto_atTop
  have hj' : Tendsto (fun j => m (j+1)) atTop atTop :=
    tendsto_atTop_mono (fun j => hm.monotone (Nat.le_succ j)) hj
  filter_upwards [hj.eventually hrange,hj'.eventually hrange,hj.eventually hclear,
    hj.eventually (hlim.eventually (gt_mem_nhds hr))] with j hu hv hc hs
  intro hl e f he hf
  have hmono : heightScale (m (j+1)) ≤ heightScale (m j) :=
    RitzMain.Analysis.ScaleSelection.dyadic_le_of_le (hm.monotone (Nat.le_succ j))
  have hbound : C*(heightScale (m j))^2+C*(heightScale (m (j+1)))^2 ≤
      2*C*(heightScale (m j))^2 := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (heightScale_pos _).le hmono 2) hC
    linarith
  apply hstep _ _ L e f _ _ (hbound.trans_lt hs) he hf
    (fun x hx => hbound.trans_lt (hc x hx))
    (fun p hp => ⟨(hu p hp).2,(hv p hp).1.le⟩) hl
  intro p hp
  rw [← mul_add]
  exact hpay j p hp

/-- The later geometric construction only has to provide the actual
uniform bounds on height differences and the two actual secants to use
the nesting field. The first two fields have no map premise. -/
structure LateHeightBounds (P : FixedFlowHeight Ω) (u : ℕ → E d → ℝ)
    (m : ℕ → ℕ) (L : ℝ≥0) (C : ℝ) : Prop where
  range : ∀ᶠ i in atTop, ∀ p ∈ frontier (P.proxy : Set (E d)),
    0 < u i p ∧ u i p ≤ P.upper
  clearance : ∀ᶠ i in atTop, ∀ x ∈ closure (P.subgraph (u i)),
    2*C*(heightScale i)^2 < infDist x (Ω : Set (E d))ᶜ
  nesting : ∀ᶠ j in atTop, LipschitzOnWith L (u (m j)) (frontier (P.proxy : Set (E d))) →
    ∀ e f : E d ≃ₜ E d,
      (∀ x, dist (e x) x ≤ C*(heightScale (m j))^2) →
      (∀ x, dist (f x) x ≤ C*(heightScale (m (j+1)))^2) →
      closure (e '' P.subgraph (u (m j))) ⊆ f '' P.subgraph (u (m (j+1)))

theorem surplus_height_bounds (hd : 0 < d) (Q : SurfaceP1Hierarchy P.proxy)
    (L : ℝ≥0) (C : ℝ) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧
      P.LateHeightBounds (Q.surplusShiftedHeight P.height A) id L C := by
  let c := 1/((1+(L:ℝ))*P.metricConstant)
  have hc : 0 < c := one_div_pos.mpr (mul_pos
    (add_pos_of_pos_of_nonneg zero_lt_one L.coe_nonneg) P.metricConstant_pos)
  let T := 2*C*((1+(P.heightLip:ℝ))*P.metricConstant)
  let B := 2*C/c + 1
  let A := max 0 (max T B) + 1
  have h : max 0 (max T B) < A := lt_add_of_pos_right _ zero_lt_one
  have hA := (le_max_left _ _).trans_lt h
  have hA' := (le_max_right _ _).trans_lt h
  have h₁ : T < A := (le_max_left _ _).trans_lt hA'
  have h₂ : B < A := (le_max_right _ _).trans_lt hA'
  have hr := P.surplus_range hd Q hA
  have hcl := P.surplus_secant_clearance hd Q hA h₁
  refine ⟨A,hA,hr,hcl,P.eventual_step hd _ id (fun _ _ h => h) L hC hr hcl ?_⟩
  intro j p hp
  exact Q.surplusShiftedHeight_secants P.proxyBounded P.height
    (P.summable_surplus hd Q) hC hc h₂ j p hp

end FixedFlowHeight

end RitzPk.Completion.Public
