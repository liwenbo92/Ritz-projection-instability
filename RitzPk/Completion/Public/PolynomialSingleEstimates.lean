import RitzPk.Completion.Public.PolynomialLiftedRun
import RitzPk.Completion.Public.PolynomialNodalSeams

/-! Analytic interface for one-clock production. All hypotheses concern
a single subdivision of a fixed reconstruction. There is no history,
Ritz bound, boundary normal assumption or transported density hypothesis. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric MeasureTheory Filter
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
  {P : BoundaryPresentation Ω q} {T : ReconstructedBoundaryReference P}

def NodalErrorMod (M : MappedMesh Ω) (q : ℕ) (A h b : ℝ) : Prop :=
  (∀ x ∈ closure (Ω : Set (E d)), dist (nodal M q x) x ≤ A*h*b) ∧
  (∀ x ∈ closure (Ω : Set (E d)), ∀ y ∈ closure (Ω : Set (E d)),
    dist (nodal M q x-x) (nodal M q y-y) ≤ A*b*dist x y)

def NodalErrorPower (M : MappedMesh Ω) (p q : ℕ) (A h : ℝ) : Prop :=
  (∀ x ∈ closure (Ω : Set (E d)), dist (nodal M q x) x ≤ A*h^(p+1)) ∧
  (∀ x ∈ closure (Ω : Set (E d)), ∀ y ∈ closure (Ω : Set (E d)),
    dist (nodal M q x-x) (nodal M q y-y) ≤ A*h^p*dist x y)

def NodalError (M : MappedMesh Ω) (q : ℕ) (A h : ℝ) : Prop :=
  NodalErrorPower M q q A h

/-- A sufficient analytic target for P03. The inverse is the particular
representative of a polynomial chart, not an ambient a.e. derivative. -/
def LocalEstimates (T : ReconstructedBoundaryReference P) : Prop :=
  ∀ κ up L : ℝ, 0 < κ → 0 < up → 0 < L →
    ∃ (A : ℝ) (F I : ℕ → ℝ), 0 < A ∧ (∀ j, 0 < F j) ∧ (∀ j, 0 < I j) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ S : RawSubdivision T.realization,
        RefShape S.mesh κ → S.mesh.maxDiameter ≤ up*h →
        NodalError S.mesh q A h ∧
          ∀ Y : Stage S.realization q, Y.mesh.MetricBounds L → DerivativeBounds Y F I

def Buffer (Ω B : TopologicalSpace.Opens (E d)) : Prop :=
  ∀ x ∈ (Ω : Set (E d)), ∀ y, dist y x ≤ 1 → y ∈ (B : Set (E d))

theorem buffer_exists (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    ∃ B : TopologicalSpace.Opens (E d), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E d)) ∧
      Buffer Ω B := by
  obtain ⟨r,hr⟩ := (isBounded_iff_subset_ball (0 : E d)).mp hΩ
  let B : TopologicalSpace.Opens (E d) := ⟨ball 0 (1+r),isOpen_ball⟩
  have h : Buffer Ω B := by
    intro x hx y hy
    exact mem_ball.mpr ((dist_triangle y x 0).trans_lt (add_lt_add_of_le_of_lt hy
      (mem_ball.mp (hr hx))))
  exact ⟨B,fun x hx => h x hx x (by simp),isBounded_ball,h⟩

theorem scaled_budget {lo h z A K : ℝ} (hp : 0 < lo) (hh : 0 ≤ h)
    (hl : lo*h ≤ z) (ha : 0 ≤ A) (j : ℕ) (hk : A/lo^j ≤ K) :
    A*h^j ≤ K*z^j := by
  have hz := (mul_nonneg hp.le hh).trans hl
  calc
    _ = A/lo^j*(lo*h)^j := by rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (pow_pos hp _).ne']
    _ ≤ A/lo^j*z^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg hp.le hh) hl j) (div_nonneg ha (pow_pos hp j).le)
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (pow_nonneg hz j)

/- Separate the small secant budget from both dyadic indices. Neither
a power law nor monotonicity of err is used in this argument. -/
set_option maxHeartbeats 1800000 in
theorem uniform_budget {p : ℕ} {P : BoundaryPresentation Ω p}
    {T : ReconstructedBoundaryReference P}
    (hd : 2 ≤ d) (hq : 1 ≤ q) (J : P.MixedJoins q)
    (err : ℝ → ℝ) (hnn : ∀ h, 0 < h → 0 ≤ err h)
    (htend : Tendsto err (𝓝[>] 0) (𝓝 0))
    (normals : ∀ C : ℝ, 0 < C → ∃ N : ℝ, 0 < N ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ {U : FixedRealization Ω} (Y : Stage U q),
        (∀ z ∈ J.selected, Y.home z = z) →
        (∀ x, dist (Y.home x) x ≤ C*h*err h) →
        (∀ x y, dist (Y.home x-x) (Y.home y-y) ≤ C*err h*dist x y) →
          NormalControl J Y (N*err h))
    (good : RawSubdivision T.realization → ℝ → Prop) (hB : Buffer Ω B)
    {κ lo : ℝ} (hκ : 0 < κ) (hlo : 0 < lo)
    (hT : ∀ L : ℝ, 0 < L →
      ∃ (A : ℝ) (F I : ℕ → ℝ), 0 < A ∧ (∀ j, 0 < F j) ∧ (∀ j, 0 < I j) ∧
        ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ S : RawSubdivision T.realization,
          RefShape S.mesh κ → good S δ →
          NodalErrorMod S.mesh q A δ (err δ) ∧
            ∀ Y : Stage S.realization q, Y.mesh.MetricBounds L → DerivativeBounds Y F I) :
    ∃ (G : PolynomialGeometryConstants) (first : ℕ), graphCost d 2 ≤ G.transport ∧
      ∀ m n : ℕ, first ≤ m → m ≤ n → err (dyadic n) ≤ (dyadic m)^q →
        ∀ S : RawSubdivision T.realization, RefShape S.mesh κ →
          lo * dyadic m ≤ S.mesh.maxDiameter → good S (dyadic n) →
          ∃ Y : Stage S.realization q, Controlled J G B Y := by
  obtain ⟨L,hL,hnorm⟩ := subdivision_metric (by omega) T.realization hκ
  obtain ⟨A,F,I,hA,hF,hI,hest⟩ := hT L hL
  obtain ⟨C,δ,r,b,hC,hδ,hr,hext⟩ :=
    extend_pair (by omega) T.realization.mesh.bounded P.oneSided hq A hA
  obtain ⟨N,hN,hnear⟩ := normals C hC
  let a := lo/2
  have ha : 0 < a := half_pos hlo
  let K := max (C/a^(q+1)) (max (C/a^q) (N/a^q))
  have hK : 0 < K := (div_pos hC (pow_pos ha (q+1))).trans_le (le_max_left _ _)
  let G : PolynomialGeometryConstants := {
    comparison := K
    comparison_pos := hK
    chartRadius := r
    chartRadius_pos := hr
    chartSlope := b
    normalized := L
    normalized_pos := hL
    forward := F
    forward_pos := hF
    inverse := I
    inverse_pos := hI
    transport := max 1 (graphCost d 2)
    transport_pos := zero_lt_one.trans_le (le_max_left _ _) }
  have ht : Tendsto dyadic atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨dyadic_tendsto_zero,Eventually.of_forall dyadic_pos⟩
  have hlim : Tendsto (fun n => err (dyadic n)) atTop (𝓝 0) := htend.comp ht
  have hval : Tendsto (fun n => C*(dyadic n * err (dyadic n))) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using (dyadic_tendsto_zero.mul hlim).const_mul C
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.1 (((ht.eventually hest).and (ht.eventually hnear)).and
    ((hlim.eventually (gt_mem_nhds hδ)).and
      (hval.eventually (gt_mem_nhds zero_lt_one))))
  refine ⟨G,m₀,le_max_right _ _,?_⟩
  intro m n hm hmn hpay S hs hlo' hup'
  obtain ⟨⟨he,hn⟩,hsmall,hunit⟩ := hm₀ n (hm.trans hmn)
  obtain ⟨herr,hjet⟩ := he S hs hup'
  have he0 := hnn _ (dyadic_pos n)
  obtain ⟨X,hv,hl,hcharts⟩ := hext S.realization (dyadic n * err (dyadic n)) (err (dyadic n))
    (mul_nonneg (dyadic_pos n).le he0) he0 (le_of_lt hsmall)
    (by simpa only [mul_assoc] using! herr.1) herr.2
  have hmetric := hnorm S hs X
  let Y := X.stage (by omega) hmetric
  have hfix (x : E d) (hx : x ∈ J.selected) : Y.home x = x :=
    (X.agrees (frontier_subset_closure (BoundaryPresentation.MixedJoins.selected_subset_frontier (P := P) J hx))).trans
      (seam_fixed J T hq S x hx)
  have hlower : a*dyadic m ≤ Y.mesh.maxDiameter := by
    have hu : S.mesh.maxDiameter ≤ 2 * Y.mesh.maxDiameter := Y.maximum.1
    dsimp only [a]
    linarith only [hu,hlo']
  have hpay' : (dyadic n * err (dyadic n)) ≤ (dyadic m)^(q+1) := by
    rw [pow_succ']
    exact mul_le_mul (dyadic_le_of_le hmn) hpay he0 (dyadic_pos m).le
  have hd₁ : C * (dyadic n * err (dyadic n)) ≤ K * Y.mesh.maxDiameter^(q+1) :=
    (mul_le_mul_of_nonneg_left hpay' hC.le).trans
      (scaled_budget ha (dyadic_pos m).le hlower hC.le _ (le_max_left _ _))
  have hd₂ : C * err (dyadic n) ≤ K * Y.mesh.maxDiameter^q :=
    (mul_le_mul_of_nonneg_left hpay hC.le).trans
      (scaled_budget ha (dyadic_pos m).le hlower hC.le _ ((le_max_left _ _).trans (le_max_right _ _)))
  have hd₃ : N * err (dyadic n) ≤ K * Y.mesh.maxDiameter^q :=
    (mul_le_mul_of_nonneg_left hpay hN.le).trans
      (scaled_budget ha (dyadic_pos m).le hlower hN.le _ ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨Y,?_,hfix,hcharts,hmetric,fun x => (hv x).trans hd₁,
    fun x y => (hl x y).trans (mul_le_mul_of_nonneg_right hd₂ dist_nonneg),?_,hjet Y hmetric⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hB x hx _ ((hv x).trans (le_of_lt hunit))
  · obtain ⟨E₀,hE,hN'⟩ := hn Y hfix (by simpa only [mul_assoc] using! hv) hl
    refine ⟨E₀,hE,?_⟩
    intro x hx hxS
    obtain ⟨v,hv',hdist,hp'⟩ := hN' x hx hxS
    refine ⟨v,hv',hdist.trans hd₃,?_⟩
    intro p hpf hnear'
    exact ⟨(hp' p hpf hnear').1,(hp' p hpf hnear').2.trans hd₃⟩

/- Use the fine scale δ for both the interpolation and the seam
estimates. The coarse scale h only enters through the two inequalities
δ ≤ h and δ^p ≤ h^q, together with the actual lower maximum. -/
set_option maxHeartbeats 1800000 in
theorem uniform_power {p : ℕ} {P : BoundaryPresentation Ω p}
    {T : ReconstructedBoundaryReference P}
    (hd : 2 ≤ d) (hrg : 1 ≤ p) (hq : 1 ≤ q) (hp : P.Holder 1) (J : P.MixedJoins q)
    (good : RawSubdivision T.realization → ℝ → Prop) (hB : Buffer Ω B)
    {κ lo : ℝ} (hκ : 0 < κ) (hlo : 0 < lo)
    (hT : ∀ L : ℝ, 0 < L →
      ∃ (A : ℝ) (F I : ℕ → ℝ), 0 < A ∧ (∀ j, 0 < F j) ∧ (∀ j, 0 < I j) ∧
        ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ S : RawSubdivision T.realization,
          RefShape S.mesh κ → good S δ →
          NodalErrorPower S.mesh p q A δ ∧
            ∀ Y : Stage S.realization q, Y.mesh.MetricBounds L → DerivativeBounds Y F I) :
    ∃ (G : PolynomialGeometryConstants) (first : ℕ), graphCost d 2 ≤ G.transport ∧
      ∀ m n : ℕ, first ≤ m → m ≤ n → (dyadic n)^p ≤ (dyadic m)^q →
        ∀ S : RawSubdivision T.realization, RefShape S.mesh κ →
          lo * dyadic m ≤ S.mesh.maxDiameter → good S (dyadic n) →
          ∃ Y : Stage S.realization q, Controlled J G B Y := by
  have ht : Tendsto (fun h : ℝ => h^p) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_pow (by omega : p ≠ 0)] using h0.pow p
  refine uniform_budget (T := T) hd hq J (fun h => h^p)
    (fun _ hh => (pow_pos hh p).le) ht ?_ good hB hκ hlo ?_
  · intro C hC
    simpa only [pow_succ',mul_assoc] using normal_rate hd hrg hp J hC
  · simpa only [NodalErrorMod,NodalErrorPower,pow_succ',mul_assoc] using hT

theorem uniform_lift (hd : 2 ≤ d) (hq : 1 ≤ q) (hp : P.Holder 1) (J : P.MixedJoins q)
    (hT : LocalEstimates T) (hB : Buffer Ω B)
    {κ lo up : ℝ} (hκ : 0 < κ) (hlo : 0 < lo) (hup : 0 < up) :
    ∃ (G : PolynomialGeometryConstants) (first : ℕ), graphCost d 2 ≤ G.transport ∧
      ∀ m : ℕ, first ≤ m → ∀ S : RawSubdivision T.realization,
        RefShape S.mesh κ → lo * dyadic m ≤ S.mesh.maxDiameter →
        S.mesh.maxDiameter ≤ up * dyadic m →
        ∃ Y : Stage S.realization q, Controlled J G B Y := by
  obtain ⟨G,m₀,hG,h⟩ := uniform_power (T := T) hd hq hq hp J
    (fun S h => S.mesh.maxDiameter ≤ up*h) hB hκ hlo (fun L hL => hT κ up L hκ hup hL)
  exact ⟨G,m₀,hG,fun m hm => h m m hm le_rfl le_rfl⟩

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
