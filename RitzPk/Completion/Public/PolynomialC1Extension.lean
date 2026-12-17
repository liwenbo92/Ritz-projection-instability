import RitzPk.Completion.Public.PolynomialMotionExtension
import RitzPk.Completion.Public.PolynomialNodalGluing
import RitzPk.Completion.Public.PolynomialInverseRates

/-! A single ambient nodal motion for a vanishing secant budget.

Use one nonnegative control H(h) tending to zero, at least h, uniformly
over all admissible subdivisions at that scale. A node with zero
residual gives an H(h)*h value estimate. The uniform closed-cover
argument therefore applies at scale H(h), while the separate value
estimate survives the bounded extension. No power law is assumed. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric Filter
open scoped Topology Classical BigOperators NNReal

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace C1

/-- Take a strict upper bound on the infimum of simultaneous good
constants. We only need this set to be nonempty on an eventual tail. -/
theorem selection {P : ℝ → ℝ → Prop}
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0, P h ε) :
    ∃ H : ℝ → ℝ≥0, Tendsto H (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, h ≤ (H h : ℝ) ∧ H h ≤ 1 ∧
        ∃ ε : ℝ, 0 < ε ∧ ε < (H h : ℝ) ∧ P h ε := by
  let A := fun h => {b : ℝ | 0 < b ∧ P h b}
  let H : ℝ → ℝ≥0 := fun h => ⟨|h| + max 0 (sInf (A h)),
    add_nonneg (abs_nonneg _) (le_max_left _ _)⟩
  have hlim : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    filter_upwards [hs (ε/2) (half_pos hε), hid.eventually (gt_mem_nhds (half_pos hε)),
      self_mem_nhdsWithin] with h hp hsmall hpos
    have hh : 0 < h := hpos
    have hbelow : BddBelow (A h) := ⟨0, fun _ h' => h'.1.le⟩
    have hle : max 0 (sInf (A h)) ≤ ε/2 :=
      max_le (half_pos hε).le (csInf_le hbelow ⟨half_pos hε,hp⟩)
    change dist (H h : ℝ) (0:ℝ) < ε
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (H h).coe_nonneg]
    change |h| + max 0 (sInf (A h)) < ε
    rw [abs_of_pos hh]
    have hsmall' : h < ε/2 := hsmall
    exact (add_lt_add_of_lt_of_le hsmall' hle).trans_eq (add_halves ε)
  refine ⟨H,hlim,?_⟩
  filter_upwards [hs 1 zero_lt_one, hlim.eventually (gt_mem_nhds zero_lt_one),
    self_mem_nhdsWithin] with h hgood hu hp
  have hh : 0 < h := hp
  have hhi : h ≤ (H h : ℝ) :=
    (le_abs_self h).trans (le_add_of_nonneg_right (le_max_left _ _))
  have hgt : sInf (A h) < (H h : ℝ) :=
    (le_max_right 0 _).trans_lt (lt_add_of_pos_left _ (abs_pos.mpr hh.ne'))
  have hex : ∃ b ∈ A h, b < (H h : ℝ) := by
    by_contra! hn
    exact hgt.not_ge (le_csInf ⟨1,zero_lt_one,hgood⟩ hn)
  obtain ⟨b,hb,hlt⟩ := hex
  have hu' : H h < 1 := hu
  exact ⟨hhi,hu'.le,b,hb.1,hlt,hb.2⟩

/-- Physical estimates with different orders in the value and secant
bounds. The reference shape hypothesis has already done its job in
obtaining the chart secants. -/
theorem glue (hq : 0 < q) (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d)))
    (R : FixedRealization Ω) {up : ℝ} (hup : 0 < up) :
    ∃ (A : ℝ) (B : ℝ≥0), 0 < A ∧
      ∀ (S : RawSubdivision R) (h : ℝ) (H : ℝ≥0), 0 < h → h ≤ H → H ≤ 1 →
        S.mesh.maxDiameter ≤ up*h → ChartSecants S.mesh q H 1 →
        (∀ x ∈ closure (Ω : Set (E d)), ‖nodal S.mesh q x - x‖ ≤ A*h) ∧
        LipschitzOnWith (B * H) (fun x => nodal S.mesh q x - x) (closure (Ω : Set (E d))) := by
  have hc : IsCompact (frontier (Ω : Set (E d))) :=
    R.mesh.bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨r,M,hr,hgraphs⟩ := PieceNormal.exists_uniform_lipschitz_boundaryGraphs hLip hc
  have hcharts : HasUniformLipschitzBoundary (Ω : Set (E d)) r M := by
    refine ⟨hr,?_⟩
    intro x hx
    obtain ⟨G,hG,hg⟩ := hgraphs x hx
    exact ⟨G,hG,hg.lipschitzOnWith⟩
  let L : ℝ≥0 := ⟨FixedChart.commonChartBound R, (FixedChart.commonChartBound_pos R).le⟩
  let V : ℝ≥0 := ⟨(L:ℝ)*up, mul_nonneg L.coe_nonneg hup.le⟩
  obtain ⟨B,hB⟩ := Prism.uniform_lip_cover (d := d) r hr M L V
  refine ⟨V,B,mul_pos (FixedChart.commonChartBound_pos R) hup,?_⟩
  intro S h H hh hlo hhi hmax he
  have hH : 0 < (H : ℝ) := hh.trans_le hlo
  let g := fun x => nodal S.mesh q x - x
  have hvalue (x) (hx : x ∈ closure (Ω : Set (E d))) :
      ‖g x‖ ≤ (V:ℝ) * (H:ℝ) * h := by
    rw [S.mesh.cover] at hx
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    rw [← FixedChart.forward_image S.mesh i] at hx
    obtain ⟨ξ,hξ,rfl⟩ := hx
    have hh' : nodal S.mesh q ((S.mesh.T i).forward ξ) = poly S.mesh q i ξ :=
      nodal_chart S.realization hq i hξ
    unfold g
    rw [hh',← dist_eq_norm]
    have hnode := from_node S hq hH zero_le_one he i ξ hξ
    rw [one_pow,mul_one] at hnode
    have hd := (CompatibleNodal.cell_diameter_le_maximum S.mesh i).trans hmax
    apply hnode.trans
    apply (mul_le_mul_of_nonneg_left hd
      (mul_nonneg hH.le (FixedChart.commonChartBound_pos R).le)).trans
    change (H:ℝ) * (L:ℝ) * (up*h) ≤ (L:ℝ) * up * (H:ℝ) * h
    exact le_of_eq (by ring)
  constructor
  · intro x hx
    exact (hvalue x hx).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right V.coe_nonneg (show (H:ℝ) ≤ 1 from hhi)) hh.le)
  refine hB hhi Ω.isOpen hcharts (fun i : Fin S.mesh.n => (S.mesh.T i).cell) g
    (fun i => (S.mesh.T i).compactCell.isClosed) S.mesh.cover.subset ?_ ?_
  · intro i
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [← FixedChart.forward_image S.mesh i] at hx hy
    obtain ⟨ξ,hξ,rfl⟩ := hx
    obtain ⟨ζ,hζ,rfl⟩ := hy
    have hchart (p) (hp : p ∈ (S.mesh.T i).refCell) :
        nodal S.mesh q ((S.mesh.T i).forward p) = poly S.mesh q i p :=
      nodal_chart S.realization hq i hp
    unfold g
    rw [hchart ξ hξ,hchart ζ hζ,NNReal.coe_mul]
    have hs := he i ξ hξ ζ hζ
    rw [one_pow,mul_one] at hs
    have hL := S.common_biLipschitz i
    have hd := (div_le_iff₀ hL.1).mp (hL.2 ξ hξ ζ hζ).1
    exact hs.trans ((mul_le_mul_of_nonneg_left hd hH.le).trans_eq (by
      change (H:ℝ) * (_ * (L:ℝ)) = _
      ring))
  · intro x hx
    apply (hvalue x hx).trans
    rw [NNReal.coe_mul,NNReal.coe_pow,pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hlo (mul_nonneg V.coe_nonneg hH.le)

theorem tail {p : ℝ → Prop} (he : ∀ᶠ h : ℝ in 𝓝[>] 0, p h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Ioc (0:ℝ) δ, p h := by
  have hn : ∀ᶠ h in 𝓝 (0:ℝ), h ∈ Ioi 0 → p h := eventually_nhdsWithin_iff.mp he
  obtain ⟨δ,hδ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  refine ⟨δ,hδ,?_⟩
  intro h hh
  have hm : h ∈ closedBall (0:ℝ) δ := by
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hh.1]
    exact hh.2
  exact hsub hm hh.1

end C1

set_option maxHeartbeats 1400000 in
/-- P07 perturbation. The modulus and the threshold precede all actual
subdivisions. The value estimate and the varying secant estimate have
independent roles in the extension. -/
theorem c1_extend (hd : 0 < d) (hq : 0 < q)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d)))
    (R : FixedRealization Ω) {κ up : ℝ} (hκ : 0 < κ) (hup : 0 < up)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℝ in 𝓝[>] 0,
      ∀ S : RawSubdivision R, RefShape S.mesh κ → S.mesh.maxDiameter ≤ up*h →
        ChartSecants S.mesh q ε 1) :
    ∃ (C δ r : ℝ) (L : ℝ≥0) (ω : ℝ → ℝ≥0), 0 < C ∧ 0 < δ ∧ 0 < r ∧
      Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ h ∈ Ioc (0:ℝ) δ,
      ∀ S : RawSubdivision R, RefShape S.mesh κ → S.mesh.maxDiameter ≤ up*h →
        ∃ X : Motion S.realization q, (∀ x, dist (X.home x) x ≤ C*h) ∧
          (∀ x y, dist (X.home x-x) (X.home y-y) ≤ (ω h:ℝ)*dist x y) ∧
          HasUniformLipschitzBoundary (X.domain : Set (E d)) r L := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  obtain ⟨H,hH,hgood⟩ := C1.selection
    (P := fun h ε => ∀ S : RawSubdivision R, RefShape S.mesh κ → S.mesh.maxDiameter ≤ up*h →
      ChartSecants S.mesh q ε 1) hs
  obtain ⟨A,K,hA,hglue⟩ := C1.glue hq hLip R hup
  obtain ⟨B,hB,hext⟩ := exists_bounded_lipschitz_extension_constant (E := E d)
  obtain ⟨r,L,τ,hr,hτ,hτ1,hcharts⟩ :=
    OneSided.exists_uniform_ambientHomeomorph_boundaryCharts hLip R.mesh.bounded.isCompact_closure
  let C := (B:ℝ)*A
  have hC : 0 < C := mul_pos (show (0:ℝ) < (B:ℝ) from hB) hA
  let ω := fun h => B*(K*H h)
  have hω : Tendsto ω (𝓝[>] 0) (𝓝 0) := by
    simpa only [ω,mul_zero] using (hH.const_mul K).const_mul B
  let η : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hη : 0 < η := by
    change (0:ℝ) < 1/2
    norm_num
  obtain ⟨δ,hδ,hsmall⟩ := C1.tail
    (hgood.and (hω.eventually (gt_mem_nhds (lt_min hτ hη))))
  refine ⟨C,δ,r,L,ω,hC,hδ,hr,hω,?_⟩
  intro h hh S hshape hmax
  obtain ⟨⟨hlo,hhi,ε,hε,hεH,hsec⟩,ht⟩ := hsmall h hh
  have hsec' : ChartSecants S.mesh q (H h) 1 := by
    intro i a ha b hb
    exact (hsec S hshape hmax i a ha b hb).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hεH.le
        (by positivity : 0 ≤ (1:ℝ)^q)) dist_nonneg)
  obtain ⟨hv,hlip⟩ := hglue S h (H h) hh.1 hlo hhi hmax hsec'
  let D := closure (Ω : Set (E d))
  let g := fun x => nodal S.mesh q x - x
  let b := K*H h
  let m : ℝ≥0 := ⟨A*h,mul_nonneg hA.le hh.1.le⟩
  obtain ⟨u,huS,hu,hmu⟩ := hext D g b m hlip hv
  have ht' : B*b < min τ η := ht
  have hbk : B*b ≤ τ := ht'.le.trans (min_le_left _ _)
  have hhalf : ((B*b : ℝ≥0) : ℝ) ≤ 1/2 :=
    show B*b ≤ η from ht'.le.trans (min_le_right _ _)
  have hk := hbk.trans_lt hτ1
  have hM (x : E d) : ‖u x‖ ≤ C*h := by
    apply (hmu x).trans
    rw [NNReal.coe_mul]
    exact (mul_assoc (B:ℝ) A h).symm.le
  let t : IsotopyTime := ⟨1,by constructor <;> norm_num⟩
  let F := ambientHomeomorph hu hk t
  have hF (x : E d) : F x = x + u x := by
    simp only [F,ambientHomeomorph_apply,t,one_smul]
  have hres (x : E d) : F x-x = u x := by rw [hF,add_sub_cancel_left]
  have hf : LipschitzWith 2 F := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (F x) (F y) ≤ 2 * dist x y
    have hbound := (ambientHomeomorph_shifted_lipschitz hu hk t 0).dist_le_mul x y
    simp only [dist_sub_right,NNReal.coe_add,NNReal.coe_one] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  have hi : LipschitzWith 2 F.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (F.symm x) (F.symm y) ≤ 2 * dist x y
    rw [dist_eq_norm,dist_eq_norm]
    have hbound := inverse_stability hu hk hM t t x y
    rw [sub_self,abs_zero,mul_zero,add_zero] at hbound
    apply hbound.trans
    apply (div_le_iff₀ (by linarith : 0 < 1-((B*b : ℝ≥0) : ℝ))).mpr
    calc
      ‖x-y‖ = 2*‖x-y‖*(1/2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have he : EqOn F (nodal S.mesh q) D := by
    intro x hx
    rw [hF,huS hx]
    dsimp only [g]
    abel
  let X : Motion S.realization q := ⟨hq,F,hf,hi,he⟩
  refine ⟨X,?_,?_,hr,?_⟩
  · intro x
    change dist (F x) x ≤ _
    rw [dist_eq_norm,hres]
    exact hM x
  · intro x y
    change dist (F x-x) (F y-y) ≤ _
    rw [hres,hres]
    exact hu.dist_le_mul x y
  · intro z hz
    obtain ⟨G,hG,hL,_⟩ := hcharts hu hk hbk t z hz
    exact ⟨G,hG,hL.lipschitzOnWith⟩

/-- The C¹ regime requires just one diameter factor at every positive
order. Center the forward polynomial on a physical point and use the
free scalar in the compact nodal estimate. -/
theorem stage_forward_linear_with (J : ℝ≥0) {d q : ℕ} (hd : 0 < d) (hq : 0 < q) :
    ∃ G : ℕ → ℝ, (∀ j, 0 < G j) ∧
      ∀ {Ω : TopologicalSpace.Opens (E d)} {U : FixedRealization Ω} (Y : Stage U q J),
        ∀ j : ℕ, 1 ≤ j → ∀ i x, x ∈ (Y.mesh.T i).refCell →
          ‖iteratedFDeriv ℝ j (Y.mesh.T i).forward x‖ ≤ G j * diam (Y.mesh.T i).cell := by
  let K := Rate.cube d q ×ˢ Rate.ref d
  have hc : IsCompact K :=
    (isCompact_closedBall (0 : Rate.Nodes d q) 1).prod
      (affineBasisHull_isCompact (FixedGrid.canonicalBasis d))
  let A := fun _ : Rate.Nodes d q × E d => ContinuousLinearMap.id ℝ (E d)
  have hA : ∀ p ∈ K, ∀ n : ℕ, ContDiffAt ℝ n A p := fun _ _ _ => contDiffAt_const
  have h := fun j : ℕ => Rate.pullback K hc A hA j Rate.model
    (fun _ _ => (Rate.smooth.of_le le_top).contDiffAt)
  choose G hG hb using h
  refine ⟨G,hG,?_⟩
  intro Ω U Y j hj i x hx
  let T := Y.mesh.T i
  let H := diam T.cell
  have hH : 0 < H := FixedChart.cell_diameter_pos hd Y.mesh i
  have href : T.refCell = Rate.ref d := Y.mesh.refSimplex i
  let o := T.forward x
  let f := fun z => T.forward z - o
  have hf (l : Fin d) : (fun z => f z l) ∈ totalDegreeSpace d q := by
    have hp : (fun z => T.forward z l) ∈ totalDegreeSpace d q := Y.degree i l
    change ((fun z => T.forward z l) - (fun _ => o l)) ∈ totalDegreeSpace d q
    exact (totalDegreeSpace d q).sub_mem hp (const_mem d q (o l))
  let a : Rate.Nodes d q := fun k => H⁻¹ • Rate.values q f k
  have ha : a ∈ Rate.cube d q := by
    apply Rate.in_cube
    intro k
    have hk : latticeNode (FixedGrid.canonicalBasis d) k ∈ T.refCell := by
      rw [href]
      exact latticeNode_mem _ hq k
    unfold a Rate.values f
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hH), ← div_eq_inv_mul,
      div_le_iff₀ hH, one_mul, ← dist_eq_norm]
    exact dist_le_diam_of_mem T.compactCell.isBounded (T.mapsForward hk) (T.mapsForward hx)
  have he (z : E d) : H • Rate.model (a,z) = f z := by
    rw [← Rate.reproduce hq f hf z]
    unfold Rate.model
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    let c := (latticeCardinal (FixedGrid.canonicalBasis d) k).val z
    change H • (c • (H⁻¹ • Rate.values q f k)) = c • Rate.values q f k
    rw [smul_comm H c, smul_inv_smul₀ hH.ne']
  have hu : ∀ᶠ t in 𝓝 x, HasFDerivAt (@id (E d)) ((1:ℝ) • A (a,t)) t :=
    Eventually.of_forall fun t => by
      rw [one_smul]
      exact hasFDerivAt_id t
  have hc' : x ∈ Rate.ref d := href.subset hx
  have hjet : ‖iteratedFDeriv ℝ j f x‖ ≤ G j * H := by
    simpa only [id_eq,he,abs_of_pos hH,one_pow,mul_one] using
      hb j a id x 1 H ⟨ha,hc'⟩ zero_lt_one hu
  have hD : fderiv ℝ f = fderiv ℝ T.forward := by
    funext z
    unfold f
    exact fderiv_sub_const o
  cases j with
  | zero => omega
  | succ n =>
    simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hD] using hjet

theorem stage_forward_linear {d q : ℕ} (hd : 0 < d) (hq : 0 < q) :
    ∃ G : ℕ → ℝ, (∀ j, 0 < G j) ∧
      ∀ {Ω : TopologicalSpace.Opens (E d)} {U : FixedRealization Ω} (Y : Stage U q),
        ∀ j : ℕ, 1 ≤ j → ∀ i x, x ∈ (Y.mesh.T i).refCell →
          ‖iteratedFDeriv ℝ j (Y.mesh.T i).forward x‖ ≤ G j * diam (Y.mesh.T i).cell :=
  stage_forward_linear_with 2 hd hq

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
