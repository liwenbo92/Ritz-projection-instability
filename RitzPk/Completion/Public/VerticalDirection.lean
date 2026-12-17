import RitzPk.Completion.Public.FlowDerivative

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (P : FixedFlowHeight Ω)

def verticalVelocity (p : E d) (h : ℝ) : E d :=
  fderiv ℝ P.flow (p,h) ((0,1) : E d × ℝ)

theorem vertical_hasDerivAt (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d)))
    (s t : ℝ) (ht : s+t ∈ Icc (-P.a) P.R) :
    HasDerivAt (fun τ : ℝ => P.flow (p,s+τ)) (P.verticalVelocity p (s+t)) t := by
  let w : E d × ℝ := (0,1)
  have hline : HasDerivAt (fun τ : ℝ => (p,s+τ)) w t := by
    have he : (fun τ : ℝ => (p,s+τ)) = (fun τ : ℝ => (p,s) + τ • w) := by
      funext τ
      apply Prod.ext <;> simp [w]
    rw [he]
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const w).const_add (p,s)
  have hin : (p,s+t) ∈ P.smoothNeighborhood :=
    P.smoothNeighborhood_contains ⟨hp,ht⟩
  have hF := (P.smooth.contDiffAt
    (P.smoothNeighborhood_open.mem_nhds hin)).differentiableAt (by simp)
  exact hF.hasFDerivAt.comp_hasDerivAt t hline

/-- Use the right-hand slopes within the given metric cylinder.
No inverse derivative or ambient rank hypothesis enters. -/
theorem vertical_speed (p : E d) (hp : p ∈ frontier (P.proxy : Set (E d)))
    (h : ℝ) (hlo : -P.a ≤ h) (hhi : h < P.R) :
    1/P.metricConstant ≤ ‖P.verticalVelocity p h‖ ∧
    ‖P.verticalVelocity p h‖ ≤ P.metricConstant := by
  have hd := P.vertical_hasDerivAt p hp h 0 (by rw [add_zero]; exact ⟨hlo,hhi.le⟩)
  have hs : Tendsto (fun t : ℝ => t⁻¹ • (P.flow (p,h+t) - P.flow (p,h)))
      (𝓝[>] 0) (𝓝 (P.verticalVelocity p h)) := by
    simpa only [zero_add,add_zero] using hd.tendsto_slope_zero_right
  change ‖P.verticalVelocity p h‖ ∈ Icc (1/P.metricConstant) P.metricConstant
  apply isClosed_Icc.mem_of_tendsto hs.norm
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < P.R-h :=
    (show ∀ᶠ t : ℝ in 𝓝 0, t < P.R-h from
      Iio_mem_nhds (sub_pos.mpr hhi)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hsmall,hpos] with t ht ht0
  have hmet := P.metric (p,h+t) ⟨hp,by change -P.a ≤ h+t; linarith,
    by change h+t ≤ P.R; linarith⟩ (p,h) ⟨hp,hlo,hhi.le⟩
  have hprod : dist (p,h+t) (p,h) = t := by
    rw [Prod.dist_eq]
    change max (dist p p) (dist (h+t) h) = _
    rw [dist_self,max_eq_right dist_nonneg,Real.dist_eq,add_sub_cancel_left,abs_of_pos ht0]
  rw [hprod] at hmet
  change ‖t⁻¹ • (P.flow (p,h+t) - P.flow (p,h))‖ ∈ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht0),← dist_eq_norm]
  constructor
  · calc
      1/P.metricConstant = t⁻¹*(t/P.metricConstant) := by
        rw [← mul_div_assoc, inv_mul_cancel₀ ht0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hmet.1 (inv_pos.mpr ht0).le
  · calc
      _ ≤ t⁻¹*(P.metricConstant*t) :=
        mul_le_mul_of_nonneg_left hmet.2 (inv_pos.mpr ht0).le
      _ = P.metricConstant := by
        rw [mul_comm P.metricConstant,← mul_assoc,inv_mul_cancel₀ ht0.ne',one_mul]

/-- The open smooth neighborhood is used for differentiating at all
points of the closed cylinder, including the endpoints. -/
theorem vertical_uniform_velocity (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ frontier (P.proxy : Set (E d)),
      ∀ h ∈ Icc (-P.a) P.R, ∀ q ∈ frontier (P.proxy : Set (E d)),
      ∀ v ∈ Icc (-P.a) P.R, dist q p < δ → |v-h| < δ →
        ‖P.verticalVelocity q v - P.verticalVelocity p h‖ ≤ ε := by
  have hc : IsCompact (frontier (P.proxy : Set (E d))) :=
    P.proxyBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hD : ContDiffOn ℝ 1 (fderiv ℝ P.flow) P.smoothNeighborhood :=
    P.smooth.fderiv_of_isOpen P.smoothNeighborhood_open
      (WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top))
  have hu := (hc.prod (isCompact_Icc (a := -P.a) (b := P.R))).uniformContinuousOn_of_continuous
    (hD.continuousOn.mono P.smoothNeighborhood_contains)
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨δ,hδ,?_⟩
  intro p hp h hh q hq v hv hqp hvh
  have hdist : dist (q,v) (p,h) < δ := by
    rw [Prod.dist_eq]
    exact max_lt hqp (by change dist v h < δ; rwa [Real.dist_eq])
  let B := fderiv ℝ P.flow (q,v) - fderiv ℝ P.flow (p,h)
  have hB : ‖B‖ ≤ ε := by
    simpa only [B,dist_eq_norm] using (hmod (q,v) ⟨hq,hv⟩ (p,h) ⟨hp,hh⟩ hdist).le
  let w : E d × ℝ := (0,1)
  have hw : ‖w‖ = 1 := by simp [w,Prod.norm_def]
  change ‖B w‖ ≤ ε
  exact (B.le_opNorm w).trans (by rw [hw,mul_one]; exact hB)

/-- Subtract the constant velocity before applying the one-dimensional
mean-value estimate. The base points need not be joined by a segment. -/
theorem vertical_chord (q : E d) (hq : q ∈ frontier (P.proxy : Set (E d)))
    (a b : ℝ) (hab : Icc a b ⊆ Icc (-P.a) P.R)
    (V : E d) (ε : ℝ) (hV : ∀ v ∈ Icc a b, ‖P.verticalVelocity q v - V‖ ≤ ε)
    (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    dist (P.flow (q,t)-P.flow (q,s)) ((t-s) • V) ≤ ε * |t-s| := by
  let f : ℝ → E d := fun v => P.flow (q,v) - v • V
  have hf (v : ℝ) (hv : v ∈ Icc a b) :
      HasDerivWithinAt f (P.verticalVelocity q v - V) (Icc a b) v := by
    have hder : HasDerivAt (fun w : ℝ => P.flow (q,w)) (P.verticalVelocity q v) v := by
      simpa only [zero_add] using P.vertical_hasDerivAt q hq 0 v
        (by rw [zero_add]; exact hab hv)
    have hlin : HasDerivAt (fun w : ℝ => w • V) V v := by
      simpa only [one_smul] using (hasDerivAt_id' v).smul_const V
    exact (hder.sub hlin).hasDerivWithinAt
  have hm := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hf hV hs ht
  have heq : P.flow (q,t) - P.flow (q,s) - (t-s) • V = f t - f s := by
    rw [sub_smul]
    dsimp only [f]
    abel
  rw [dist_eq_norm,heq]
  simpa only [Real.norm_eq_abs] using hm

/-- One radius is fixed before any height, base point or nearby fibre
is chosen. The normalized direction is that of increasing time. -/
theorem vertical_direction (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r ≤ P.lower/4 ∧ r ≤ (P.R-P.upper)/2 ∧
    ∀ p ∈ frontier (P.proxy : Set (E d)), ∀ h : ℝ, P.lower/2 ≤ h → h ≤ P.upper →
    ∃ n : E d, ∃ b : ℝ, ‖n‖ = 1 ∧ 1/P.metricConstant ≤ b ∧ b ≤ P.metricConstant ∧
    ∀ q ∈ frontier (P.proxy : Set (E d)), dist q p ≤ r →
    ∀ s t : ℝ, |s-h| ≤ r → |t-h| ≤ r →
      dist (P.flow (q,t)-P.flow (q,s)) ((t-s) • (b • n)) ≤ ε*|t-s| := by
  obtain ⟨δ,hδ,hmod⟩ := P.vertical_uniform_velocity ε hε
  let r := min (δ/2) (min (P.lower/4) ((P.R-P.upper)/2))
  have hr : 0 < r := lt_min (half_pos hδ)
    (lt_min (div_pos P.lower_pos (by norm_num)) (half_pos (sub_pos.mpr P.upper_R)))
  have hδ' : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr₀ : r ≤ P.lower/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁ : r ≤ (P.R-P.upper)/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r,hr,hr₀,hr₁,?_⟩
  intro p hp h hlo hhi
  have hh : -P.a ≤ h := by linarith [P.a_pos,P.lower_pos]
  have hR := hhi.trans_lt P.upper_R
  obtain ⟨hb,hB⟩ := P.vertical_speed p hp h hh hR
  have hv : P.verticalVelocity p h ≠ 0 :=
    norm_pos_iff.mp ((div_pos one_pos P.metricConstant_pos).trans_le hb)
  refine ⟨NormedSpace.normalize (P.verticalVelocity p h),‖P.verticalVelocity p h‖,
    NormedSpace.norm_normalize hv,hb,hB,?_⟩
  intro q hq hqp s t hs ht
  rw [NormedSpace.norm_smul_normalize]
  have hm {v : ℝ} : v ∈ Icc (h-r) (h+r) ↔ |v-h| ≤ r := by
    rw [mem_Icc,abs_le]
    constructor <;> rintro ⟨u,w⟩ <;> constructor <;> linarith
  have hsub : Icc (h-r) (h+r) ⊆ Icc (-P.a) P.R := by
    rintro v ⟨u,w⟩
    constructor <;> linarith [P.a_pos,P.lower_pos,P.upper_R]
  refine P.vertical_chord q hq (h-r) (h+r) hsub (P.verticalVelocity p h) ε ?_
    s t (hm.mpr hs) (hm.mpr ht)
  intro v hvm
  exact hmod p hp h ⟨hh,hR.le⟩ q hq v (hsub hvm) (hqp.trans_lt hδ')
    ((hm.mp hvm).trans_lt hδ')

end RitzPk.Completion.Public.FixedFlowHeight
