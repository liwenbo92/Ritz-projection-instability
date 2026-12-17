import RitzPk.LocalDefectData

/-! The compact-test approximation, two-sided converse and local/global
comparison are stated for raw sequences of fixed realizations. Their
proofs use the existing cell estimates and no global shape constant. -/

noncomputable section
set_option autoImplicit false

namespace RitzPk.LocalDefect
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter MeasureTheory Metric
open Completion Completion.Public Completion.CoordinateNecessity Completion.FullMappedNodal
open scoped Classical Topology NNReal ENNReal BigOperators Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- This is a one-direction construction. In particular the omitted
neighbor hypothesis must not be read as a new necessity claim. -/
theorem density_of_coordinateCost (B : ℕ → FixedRealization Ω)
    (k : ℕ) (hk : 1≤k) (fine : Fine B)
    (reference : ReferenceGeometry B)
    (inverse : ∀ K : Set (E d), IsCompact K → K⊆(Ω : Set (E d)) →
      ∃ L : ℝ, 0<L ∧ ∀ᶠ j in atTop, ∀ i,
        (((B j).mesh.T i).cell∩K).Nonempty →
        ∀ᵐ x ∂volume.restrict ((B j).mesh.T i).cell,
          diam ((B j).mesh.T i).cell *
            ‖fderiv ℝ ((B j).mesh.T i).inverse x‖≤L)
    (consistent : ∀ K : Set (E d), IsCompact K → K⊆(Ω : Set (E d)) →
      Tendsto (fun j => coordinateCost (B j).mesh k K) atTop (𝓝 0)) :
    Density B k := by
  apply allLater_H01Approximation_of_tests Ω (fun j => ((B j).mesh.pkStage k).V)
  intro φ ε hε
  have hkpos : 0<k := by omega
  obtain ⟨r,R,hr,hR,href⟩ := reference
  obtain ⟨δ,hδ,hK,hKΩ⟩ := compact_test_support_enlargement Ω φ
  let K := cthickening δ (tsupport (φ : E d → ℝ))
  have hφK : tsupport (φ : E d → ℝ)⊆K := self_subset_cthickening _
  obtain ⟨L,hL,hinverse⟩ := inverse K hK hKΩ
  obtain ⟨C₀,hC₀,hvalue⟩ := PolynomialNodal.exists_cardinalModel_value_bound d k
  obtain ⟨C₁,hC₁,hderivative⟩ := PolynomialNodal.exists_cardinalModel_bound d k
  obtain ⟨Bφ,hBφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  have hφD : ContDiff ℝ 1 (fderiv ℝ (φ : E d → ℝ)) :=
    (φ.contDiff.of_le (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))).fderiv_right (by norm_num)
  obtain ⟨Dφ,hDφ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    (φ.hasCompactSupport.fderiv ℝ) hφD one_ne_zero
  let H (j : ℕ) : ℝ := max (B j).mesh.maxDiameter 0
  let V : ℝ := (Fintype.card (BaryIndex d k) : ℝ)*C₀*(Bφ : ℝ)
  let A : ℝ := (Fintype.card (BaryIndex d k) : ℝ)*C₁*
    (((d+1 : ℕ) : ℝ)/r)*(Dφ : ℝ)*L
  let W : ℝ := 2*(Bφ : ℝ)^2
  let bound (j : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal ((V*H j)^2)*volume K +
      ENNReal.ofReal (2*(A*H j)^2)*volume K +
      ENNReal.ofReal W*coordinateCost (B j).mesh k K
  have hH : Tendsto H atTop (𝓝 0) := by
    simpa only [H,max_self] using fine.max
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hb : Tendsto bound atTop (𝓝 0) := by
    have hv₀ : Tendsto (fun j => ENNReal.ofReal ((V*H j)^2)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_pow (by decide : 2≠0),ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal ((hH.const_mul V).pow 2)
    have hg₀ : Tendsto (fun j => ENNReal.ofReal (2*(A*H j)^2)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_pow (by decide : 2≠0),ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal (((hH.const_mul A).pow 2).const_mul 2)
    have hv := ENNReal.Tendsto.mul_const (b := volume K) hv₀ (Or.inr hK.measure_lt_top.ne)
    have hg := ENNReal.Tendsto.mul_const (b := volume K) hg₀ (Or.inr hK.measure_lt_top.ne)
    have hw := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal W) (consistent K hK hKΩ)
      (Or.inr ENNReal.ofReal_ne_top)
    simpa only [bound,zero_mul,mul_zero,zero_add] using! (hv.add hg).add hw
  have hεsq : (0 : ℝ≥0∞)<ENNReal.ofReal (ε^2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε)
  filter_upwards [fine.eventually (gt_mem_nhds hδ),hinverse,
    hb.eventually (gt_mem_nhds hεsq)] with j hj hInv hbound
  have hstar : ∀ (i : Fin (B j).mesh.n) (a : BaryIndex d k),
      φ (PolynomialNodal.physicalNode (B j).mesh i a)≠0 →
        ((B j).mesh.T i).cell⊆K :=
    fun i a ha => active_cell_subset_thickening (B j).mesh k hkpos φ
      hj.le i a ha
  obtain ⟨u,hu,hDu⟩ := exists_fullMappedPk_interpolant (B j) k hkpos φ
    K hstar hK hKΩ
  refine ⟨u,?_⟩
  have hdiam : ∀ i, diam ((B j).mesh.T i).cell≤H j := fun i =>
    (CompatibleNodal.cell_diameter_le_maximum (B j).mesh i).trans
      (le_max_left _ _)
  have henergy := errorEnergy_le (B j) k hkpos hBφ
    (φ.contDiff.differentiable (by simp)) hDφ K hK hKΩ hφK hstar
    hC₀.le hC₁.le hvalue hderivative hr hL.le (le_max_right _ _)
    hdiam (fun i => (href j i).1) hInv
  have hgraph : ENNReal.ofReal (‖H01_test Ω φ-(show H01 Ω from u.val)‖^2)≤
      errorEnergy (B j).mesh k φ :=
    H01_error_le_representative_energy φ (show H01 Ω from u.val)
      (interpolant (B j).mesh k φ) hu hDu
  have hsquared : ENNReal.ofReal (‖H01_test Ω φ-(show H01 Ω from u.val)‖^2)<
      ENNReal.ofReal (ε^2) := hgraph.trans_lt (henergy.trans_lt hbound)
  have hreal : ‖H01_test Ω φ-(show H01 Ω from u.val)‖^2<ε^2 :=
    (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos hε)).mp hsquared
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hreal

theorem weighted_half_budget {e B : ℝ} (he : 0 < e) (hB : 0 ≤ B) :
    B*(e/(2*(B+1))) ≤ e/2 := by
  have hden : 0 < 2*(B+1) := by positivity
  have hsmall : 0 ≤ e/(2*(B+1)) := (div_pos he hden).le
  have hc : (2*(B+1))*(e/(2*(B+1))) = e :=
    mul_div_cancel₀ _ hden.ne'
  nlinarith

set_option maxHeartbeats 500000 in
/-- Genuine complete-coordinate necessity.  All hypotheses are the
original two-sided hypotheses, and the conclusion is the actual
nonnegative coordinate-defect cost on each fixed compact subset. -/
theorem coordinateCost_of_density_twoSided
    (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) (B : ℕ → FixedRealization Ω)
    (fine : Fine B)
    (reference : ReferenceGeometry B)
    (normalized : MetricControl B)
    (dense : Density B k) :
    ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
      Tendsto (fun j => FullMappedNodal.coordinateCost (B j).mesh k K)
        atTop (𝓝 0) := by
  intro K hK hKΩ
  have hdpos : 0 < d := by omega
  have hkpos : 0 < k := by omega
  obtain ⟨r,R,hr,hR,href⟩ := reference
  obtain ⟨δ₀,hδ₀,U,hU,hUΩ,hKU,φ,hφ,hbuffer⟩ :=
    exists_cutoff_coordinate_buffer Ω K hK hKΩ
  obtain ⟨L,hL,hmetric⟩ := normalized U hU hUΩ
  have hUfinite : volume U ≠ ⊤ := hU.measure_lt_top.ne
  let V : ℝ := (volume U).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hvolumeE : volume U = ENNReal.ofReal V :=
    (ENNReal.ofReal_toReal hUfinite).symm
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases htop : ε = ⊤
  · exact Eventually.of_forall (fun _ => htop ▸ le_top)
  have hεreal : 0 < ε.toReal := ENNReal.toReal_pos (ne_of_gt hε) htop
  let δ : ℝ := ε.toReal/(2*((d : ℝ)^2*V+1))
  have hδ : 0 < δ := div_pos hεreal (by positivity)
  obtain ⟨A,hA,hlocal⟩ :=
    exists_local_coordinateCost_control hdpos k hkpos hr hR hL δ hδ
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  let ρ : ℝ := Real.sqrt (ε.toReal/(2*((d : ℝ)^2*A+1)))
  have hρarg : 0 < ε.toReal/(2*((d : ℝ)^2*A+1)) :=
    div_pos hεreal (by positivity)
  have hρ : 0 < ρ := Real.sqrt_pos.2 hρarg
  have hρsq : ρ^2 = ε.toReal/(2*((d : ℝ)^2*A+1)) := Real.sq_sqrt hρarg.le
  have hdense : ∀ᶠ j in atTop, ∀ t : Fin d,
      ∃ u : ((B j).mesh.pkStage k).V,
        ‖H01_test Ω (φ t)-(show H01 Ω from u.val)‖ < ρ :=
    Filter.eventually_all.2 (fun t => dense (H01_test Ω (φ t)) ρ hρ)
  have hfirst : (d : ℝ)^2*δ*V ≤ ε.toReal/2 := by
    calc
      _ = ((d : ℝ)^2*V)*δ := by ring
      _ ≤ _ := weighted_half_budget hεreal (mul_nonneg (sq_nonneg _) hV)
  have hsecond : (d : ℝ)^2*A*ρ^2 ≤ ε.toReal/2 := by
    rw [hρsq]
    exact weighted_half_budget hεreal (mul_nonneg (sq_nonneg _) hA0)
  have hbudget : (d : ℝ)^2*δ*V+((d : ℝ)*A)*((d : ℝ)*ρ^2) ≤ ε.toReal := by
    calc
      _ = (d : ℝ)^2*δ*V+(d : ℝ)^2*A*ρ^2 := by ring
      _ ≤ ε.toReal/2+ε.toReal/2 := add_le_add hfirst hsecond
      _ = _ := by ring
  filter_upwards [fine.eventually (gt_mem_nhds hδ₀),hmetric,hdense]
    with j hj hmetricj hdensej
  choose u hu using hdensej
  have hwhole : ∀ i, (((B j).mesh.T i).cell∩K).Nonempty →
      ((B j).mesh.T i).cell ⊆ U :=
    hbuffer (B j).mesh hj.le
  have hmetricK : ∀ i, (((B j).mesh.T i).cell∩K).Nonempty →
      ∀ x∈((B j).mesh.T i).refCell,
        ∀ y∈((B j).mesh.T i).refCell,
          (diam ((B j).mesh.T i).cell/L)*dist x y ≤
            dist (((B j).mesh.T i).forward x)
              (((B j).mesh.T i).forward y) ∧
          dist (((B j).mesh.T i).forward x)
              (((B j).mesh.T i).forward y) ≤
            L*diam ((B j).mesh.T i).cell*dist x y := by
    intro i hi
    apply hmetricj i
    obtain ⟨x,hx,hxK⟩ := hi
    exact ⟨x,hx,hKU hxK⟩
  have hbound := hlocal Ω (B j) K U hwhole (href j) hmetricK φ hφ u
  have hsum : (∑ t : Fin d,
      ENNReal.ofReal (‖H01_test Ω (φ t)-(show H01 Ω from (u t).val)‖^2)) ≤
        ENNReal.ofReal ((d : ℝ)*ρ^2) := by
    calc
      _ ≤ ∑ _t : Fin d, ENNReal.ofReal (ρ^2) := by
        apply Finset.sum_le_sum
        intro t _
        apply ENNReal.ofReal_mono
        exact (sq_le_sq₀ (norm_nonneg _) hρ.le).mpr (hu t).le
      _ = (d : ℝ≥0∞)*ENNReal.ofReal (ρ^2) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ = _ := by rw [ENNReal.ofReal_mul hd0,ENNReal.ofReal_natCast]
  calc
    _ ≤ ENNReal.ofReal ((d : ℝ)^2*δ)*volume U+
        ENNReal.ofReal ((d : ℝ)*A)*
          ∑ t : Fin d, ENNReal.ofReal (‖H01_test Ω (φ t)-(show H01 Ω from (u t).val)‖^2) := hbound
    _ ≤ ENNReal.ofReal ((d : ℝ)^2*δ)*volume U+
        ENNReal.ofReal ((d : ℝ)*A)*ENNReal.ofReal ((d : ℝ)*ρ^2) :=
      add_le_add le_rfl (mul_le_mul_right hsum _)
    _ = ENNReal.ofReal ((d : ℝ)^2*δ*V+((d : ℝ)*A)*((d : ℝ)*ρ^2)) := by
      rw [hvolumeE,ENNReal.ofReal_add
        (mul_nonneg (mul_nonneg (sq_nonneg _) hδ.le) hV)
        (mul_nonneg (mul_nonneg hd0 hA0) (mul_nonneg hd0 (sq_nonneg _))),
        ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hδ.le),
        ENNReal.ofReal_mul (mul_nonneg hd0 hA0)]
    _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_mono hbudget
    _ = ε := ENNReal.ofReal_toReal htop

/-- Local coordinate consistency is sufficient without a neighbor hypothesis. -/
theorem density_of_consistent
    (k : ℕ) (hk : 1 ≤ k) (B : ℕ → FixedRealization Ω) (fine : Fine B)
    (reference : ReferenceGeometry B) (inverse : InverseControl B)
    (I : ∀ j, CompleteNodalInterpolation (B j).mesh k)
    (consistent : Consistent B k I) : Density B k := by
  apply density_of_coordinateCost B k hk fine reference inverse
  intro K hK hKΩ
  have he (j : ℕ) := (I j).coordinateDefectSquared_eq_cost (by omega : 0<k) K
  simpa only [he,
    FullMappedNodal.coordinateCost] using consistent K hK hKΩ

/-- Two-sided metric control on the relevant compact sets suffices for
the converse without comparing remote cells. -/
theorem density_iff_two_sided (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : ℕ → FixedRealization Ω) (fine : Fine B)
    (reference : ReferenceGeometry B) (normalized : MetricControl B)
    (I : ∀ j, CompleteNodalInterpolation (B j).mesh k) :
    Density B k ↔ Consistent B k I := by
  constructor
  · intro dense K hK hKΩ
    have h := coordinateCost_of_density_twoSided
      hd k hk B fine reference normalized dense K hK hKΩ
    have he (j : ℕ) :=
      (I j).coordinateDefectSquared_eq_cost (by omega : 0<k) K
    simpa only [he,FullMappedNodal.coordinateCost] using h
  · exact density_of_consistent k hk B fine reference
      (localInverseControl_of_localMetricControl (by omega) B normalized) I

/-- A uniform global inverse derivative bound identifies the global
and all compact-interior defects independently of the neighbor ratios. -/
theorem local_iff_global (k : ℕ) (hk : 1 ≤ k)
    (B : ℕ → FixedRealization Ω)
    (reference : ReferenceGeometry B) (inverse : GlobalInverse B)
    (I : ∀ j, CompleteNodalInterpolation (B j).mesh k) :
    Consistent B k I ↔
      Tendsto (fun j => (I j).coordinateDefectSquared (Ω : Set (E d))) atTop (𝓝 0) := by
  obtain ⟨L,hL,hinverse⟩ := inverse
  obtain ⟨r,R,hr,hR,href⟩ := reference
  obtain ⟨A,hA,hbound⟩ := PolynomialNodal.exists_uniform_coordinateDefect_bound
    d k (by omega) hr hL
  have bound (j : ℕ) (i : Fin (B j).mesh.n) :
      ∀ᵐ x ∂volume.restrict ((B j).mesh.T i).cell,
        ENNReal.ofReal (‖fderiv ℝ
          (PolynomialNodal.coordinateField (B j).mesh k i) x-
          ContinuousLinearMap.id ℝ (E d)‖^2) ≤ ENNReal.ofReal A := by
    filter_upwards [hbound Ω (B j) i (href j i).1 (hinverse j i)] with x hx
    exact ENNReal.ofReal_le_ofReal hx
  have h := CellIntegral.local_iff_global
    (fun j => (B j).mesh)
    (fun j i x => ENNReal.ofReal (‖fderiv ℝ
      (PolynomialNodal.coordinateField (B j).mesh k i) x-
      ContinuousLinearMap.id ℝ (E d)‖^2)) hA.le bound
  have he (j : ℕ) (K : Set (E d)) :=
    (I j).coordinateDefectSquared_eq_cost (by omega : 0<k) K
  simpa only [Consistent,he] using h

end RitzPk.LocalDefect
