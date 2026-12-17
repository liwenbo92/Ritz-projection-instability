import RitzPk.DomainV5Position

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.V09Audit
open RitzMain.Geometry.Collar RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.Geometry
open scoped Classical Topology NNReal
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def cost (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) :=
  Q.surplusTail P.height m + (heightScale m)^2

theorem preselect (hd : 2 ≤ d) (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) :
    ∃ shift, Nonempty (FaithfulBackground P Q (cost P Q) shift id) := by
  obtain ⟨B₀,fit⟩ := P.fitted_prisms hd Q
  have hp : 0 < d := by omega
  obtain ⟨L,hslope⟩ := Q.uniform_shifted_lipschitz hd (P.proxySmooth 2)
    P.height P.heightLipschitz
  obtain ⟨C,ε,hC,hε,extend⟩ :=
    SecantAmbient.exists_uniform hp B₀.error B₀.error_nonneg B₀.lip
  obtain ⟨A,hA,hlate⟩ := P.surplus_height_bounds hp Q L C hC.le
  let e := fun m => Q.surplusTail P.height m+(heightScale m)^2
  let shift := fun m => 2*Q.surplusTail P.height m+A*(heightScale m)^2
  have heq : Q.surplusShiftedHeight P.height A =
      fun m x => Q.nodal m P.height x - shift m := by
    funext m x
    unfold SurfaceP1Hierarchy.surplusShiftedHeight shift
    ring
  rw [heq] at hlate
  have hlim : Tendsto e atTop (𝓝 0) := by
    simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0), add_zero] using
      (P.surplusTail_small hp Q).add (heightScale_tendsto_zero.pow 2)
  have route : HeightRoute P Q e shift id L C := by
    refine ⟨fun _ _ h => h,⟨0,fun t _ => ⟨t,le_rfl,by simp only [id_eq]; omega⟩⟩,
      fun m => le_add_of_nonneg_left (Q.surplusTail_nonneg P.height m),hlim,
      ⟨3+A,by positivity,?_⟩,fun m => hslope m (shift m),hlate⟩
    intro m x hx
    have h := Q.surplusShiftedHeight_gap P.proxyBounded P.height
      P.heightLipschitz.continuousOn (P.summable_surplus hp Q) A m x hx
    rw [heq] at h
    have hs := Q.surplusTail_nonneg P.height m
    refine ⟨(add_nonneg hs (mul_nonneg hA.le (sq_nonneg _))).trans h.1,h.2.trans ?_⟩
    unfold e
    nlinarith [mul_nonneg hA.le hs,sq_nonneg (heightScale m)]
  obtain ⟨Z⟩ := fit.background hp hC hε extend route
  exact ⟨shift,⟨Z⟩⟩

def PositionAt (Ω D : Set (E d)) (W : E d ≃ₜ E d) (a : ℝ) :=
  W '' Ω = D ∧
  (∀ x, dist (W x) x ≤ a ∧ dist (W.symm x) x ≤ a) ∧
  hausdorffDist (frontier D) (frontier Ω) ≤ a ∧ deepInterior Ω a ⊆ D

theorem relax {W : E d ≃ₜ E d} {D : Set (E d)} {c t a : ℝ}
    (h : SecantAmbient.Composite W (Ω : Set (E d)) D c t) (ht : c*t ≤ a) :
    PositionAt (Ω : Set (E d)) D W a :=
  ⟨h.domainImage,fun x => ⟨(h.displacement x).trans ht,(h.inverseDisplacement x).trans ht⟩,
    h.hausdorff.trans ht,fun _ hx => h.coreInclusion ⟨hx.1,ht.trans_lt hx.2⟩⟩

/-- A background for every late level, fixed before degree and grading. -/
def InnerRows (hd : 2 ≤ d) (rate : ℝ → ℝ) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) : Prop :=
  ∃ (shift : ℕ → ℝ) (Z : FaithfulBackground P Q (cost P Q) shift id) (C : ℝ), 0 < C ∧
    (∀ m ≥ Z.offset, ∃ i, Z.grid.level i = m ∧
      PositionAt (Ω : Set (E d)) (Z.grid.domain i : Set (E d)) (Z.W i) (C*rate (heightScale m))) ∧
    ∀ k : ℕ, 1 ≤ k → ∃ S : MovingSupply Z.grid k,
    ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν →
    ∃ A : MovingChoice S ell Λ ν,
      StrictMono A.index ∧ InnerExtras k hd S.constants ell Λ ν (A.family hd) ∧
      (A.family hd).H01Converges ∧
      ∀ j, let i := A.index j
           let M := (A.stageData j).mesh
           let D := (Z.grid.domain i : Set (E d))
           closure D ⊆ (Z.grid.domain (A.index (j+1)) : Set (E d)) ∧
           topCellBoundaryContactFaces d D M.complex =
             topCellBoundaryContactFaces d D (Z.grid.mesh i).complex ∧
           PositionAt (Ω : Set (E d)) D (Z.W i) (C*rate (M.maxDiameter/Z.grid.a)) ∧
           ∀ s : simplicialTopCells M.complex,
             (simplicialTopCellHull M.complex s ∩ frontier D).Nonempty →
             let t := diam (simplicialTopCellHull M.complex s)
             M.maxDiameter ≤ Z.grid.b/Z.grid.a*t ∧
             PositionAt (Ω : Set (E d)) D (Z.W i) (C*rate (t/Z.grid.a))

theorem rows (hd : 2 ≤ d) (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (rate : ℝ → ℝ) (hm : ∀ x y, 0 < x → x ≤ y → rate x ≤ rate y)
    (he : ∃ L : ℝ, 0 < L ∧ ∀ m, cost P Q m ≤ L*rate (heightScale m)) :
    InnerRows hd rate P Q := by
  obtain ⟨shift,⟨Z⟩⟩ := preselect hd P Q
  obtain ⟨L,hL,he⟩ := he
  let C := Z.bounds.rate * L
  have hc : 0 < C := mul_pos Z.bounds.rate_pos hL
  have late (m) (h : Z.offset ≤ m) : ∃ i, Z.grid.level i = m :=
    ⟨m-Z.offset,by rw [Z.level,id_eq,Nat.add_sub_of_le h]⟩
  have all (i) : Z.bounds.rate * cost P Q (Z.grid.level i) ≤
      C * rate (heightScale (Z.grid.level i)) :=
    (mul_le_mul_of_nonneg_left (he _) Z.bounds.rate_pos.le).trans_eq (mul_assoc _ _ _).symm
  refine ⟨shift,Z,C,hc,?_,?_⟩
  · intro m h
    obtain ⟨i,rfl⟩ := late m h
    exact ⟨i,rfl,relax (Z.composite i) (all i)⟩
  intro k hk
  obtain ⟨seed⟩ := enclosedSeedExists d k hd hk
  obtain ⟨S⟩ := Z.grid.supply hd hk seed
  refine ⟨S,?_⟩
  intro ell Λ ν hell hΛ hν
  have dense (m) (h : Z.grid.level 0 ≤ m) : ∃ i, Z.grid.level i = m :=
    late m (by simpa [Z.level] using h)
  obtain ⟨A⟩ := S.choose_levels 0 (fun m h => by
    obtain ⟨i,hi⟩ := dense m h
    exact ⟨i,hi.ge,by omega⟩) hell hΛ hν
  have strict := A.strict dense
  have inner := A.inner hd hk
  refine ⟨A,strict,inner,H01Converges_of_H01Approximation _ Z.grid.bounded inner.approximation,?_⟩
  intro j i M D
  have pos (t) (h : Z.grid.a * heightScale (Z.grid.level i) ≤ t) :
      PositionAt (Ω : Set (E d)) D (Z.W i) (C * rate (t/Z.grid.a)) :=
    relax (Z.composite i) ((all i).trans (mul_le_mul_of_nonneg_left
      (hm _ _ (heightScale_pos _) ((le_div_iff₀' Z.grid.a_pos).mpr h)) hc.le))
  refine ⟨Z.grid.strict_of_lt (strict (Nat.lt_succ_self j)),S.boundaryContact _ (A.ready j) j,
    pos _ (A.size j).1,?_⟩
  intro s hs t
  have h : Z.grid.a * heightScale (Z.grid.level i) ≤ t := S.boundary_lower _ (A.ready j) j s hs
  refine ⟨(A.size j).2.trans ?_,pos t h⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ Z.grid.a_pos]
  exact (mul_right_comm _ _ _).le.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h Z.grid.b_pos.le)

theorem inner_lipschitz (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (Ω : Set (E d))) (hn : (Ω : Set (E d)).Nonempty)
    (h : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    ∃ (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy), InnerRows hd id P Q := by
  obtain ⟨P,⟨Q⟩⟩ := flow_with_hierarchy hd hb hn h
  refine ⟨P,Q,rows hd P Q id (fun _ _ _ h => h) ?_⟩
  have hK : 0 < (P.heightLip:ℝ)*Q.b+1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg P.heightLip.coe_nonneg Q.b_pos.le) zero_lt_one
  refine Q.surplusTail_rate P.proxyBounded P.proxyNonempty (by omega) P.height
    P.heightLipschitz.continuousOn heightScale ?_ (fun m => (heightScale_succ m).le) _ hK ?_
  · intro m
    rw [sq]
    have h : heightScale m ≤ 1 := by
      unfold heightScale
      exact pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_of_le_one_right (heightScale_pos m).le h
  · intro m
    exact (le_add_of_nonneg_right (sq_nonneg ((heightScale m)))).trans
      (Q.bestWithSafety_lipschitz P.height P.heightLipschitz m)

theorem inner_C1 (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (Ω : Set (E d))) (hn : (Ω : Set (E d)).Nonempty)
    (h : HasOneSidedRegularBoundary (Ω : Set (E d)) 1)
    (σ : ℝ → ℝ) (hs : Monotone σ) (hts : Tendsto σ (𝓝[>] 0) (𝓝 0)) :
    ∃ (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (μ : ℝ → ℝ),
      Monotone μ ∧ Tendsto μ (𝓝[>] 0) (𝓝 0) ∧ (∀ t, 0 < t → t ≤ μ t) ∧
      (∀ t, σ t ≤ μ t) ∧ InnerRows hd (fun t => t * μ t) P Q := by
  obtain ⟨P,Q,hreg⟩ := intrinsic_C1_flow_presentation hd hb hn h
  let H := fun z : Q.Flag => Classical.choice (hreg z.val.1 z.val.2 z.property)
  let g : Q.Flag → E d → ℝ := fun z => (H z).value
  have hg : Q.ExtendsHeight P.height g := fun z x hx => (H z).agrees x hx
  have hdiff : ∀ z x, x ∈ Q.patch z → ContDiffAt ℝ 1 (g z) x :=
    fun z _ hx => (H z).regular.contDiffAt
      ((H z).neighborhood_open.mem_nhds ((H z).contains hx))
  obtain ⟨ω,hm,ht,hl,he⟩ := Q.macro_c1_rate P.proxyBounded P.proxyNonempty (by omega)
    P.height P.heightLipschitz.continuousOn g hg hdiff

  let μ := fun t => max (ω t) (σ t)
  have hμ : Monotone μ := fun _ _ h => max_le_max (hm h) (hs h)
  have hl' (t) (ht : 0 < t) : t ≤ μ t := (hl t ht).trans (le_max_left _ _)
  refine ⟨P,Q,μ,hμ,by simpa [μ] using ht.max hts,hl',fun t => le_max_right _ _,rows hd P Q _ ?_ ?_⟩
  · intro x y hx hxy
    exact mul_le_mul hxy (hμ hxy) (hx.le.trans (hl' x hx)) (hx.le.trans hxy)
  obtain ⟨L,hL,hcost⟩ := he
  refine ⟨L,hL,fun j => (hcost j).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (heightScale_pos _).le) hL.le

theorem inner_holder (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (Ω : Set (E d))) (hn : (Ω : Set (E d)).Nonempty)
    (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (h : HasIntrinsicHolderBoundary Ω 1 α) :
    ∃ (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy),
      InnerRows hd (fun t => t^(1+α)) P Q := by
  obtain ⟨P,Q,hreg⟩ := intrinsic_holder_flow_presentation hd hb hn α hα hα1 h
  have hw (z : Q.Flag) := hreg z.val.1 z.val.2 z.property
  let H := fun z : Q.Flag => (hw z).choose
  let g : Q.Flag → E d → ℝ := fun z => (H z).value
  have hg : Q.ExtendsHeight P.height g := fun z x hx => (H z).agrees x hx
  have hdiff : ∀ z x, x ∈ Q.patch z → ContDiffAt ℝ 1 (g z) x :=
    fun z _ hx => (H z).regular.contDiffAt
      ((H z).neighborhood_open.mem_nhds ((H z).contains hx))
  have he := Q.macro_holder_rate P.proxyBounded P.proxyNonempty (by omega)
    P.height P.heightLipschitz.continuousOn g hg hdiff α hα hα1
    (fun z => (hw z).choose_spec)

  exact ⟨P,Q,rows hd P Q _ (fun _ _ hx hxy =>
    Real.rpow_le_rpow hx.le hxy (by positivity)) he⟩

end RitzPk.V09Audit
end
