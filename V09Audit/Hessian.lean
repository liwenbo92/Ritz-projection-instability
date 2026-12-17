import RitzPk.CompactInterpolation
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace RitzPk.CompactInterpolation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric Completion Completion.PolynomialNodal
open Filter MeasureTheory
open scoped Classical NNReal Distributions Topology
variable {d k : ℕ} {κ : ℝ} {Ω : TopologicalSpace.Opens (E d)}

theorem uniform (d k : ℕ) (hk : 1 ≤ k) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : E d → ℝ), ContDiff ℝ k f →
      ∀ L : ℝ≥0, LipschitzWith L (iteratedFDeriv ℝ k f) → CellEstimate k f κ (C*L) := by
  obtain ⟨A,hA,ha⟩ := cardinal_constants d k hκ
  refine ⟨1 + (Fintype.card (BaryIndex d k) : ℝ)*A,by positivity,?_⟩
  intro f hf L hL
  rw [add_mul,one_mul]
  let B := (Fintype.card (BaryIndex d k) : ℝ) * A * (L : ℝ)
  intro b S hb hbd hr hshape x hx
  have hsv : Convex ℝ S := by rw [← hb]; exact convex_convexHull _ _
  obtain ⟨P,hP⟩ := scalarTaylor hk hf hL hsv hbd ⟨x,hx⟩
  let c : BaryIndex d k → ℝ := fun a => f (latticeNode b a) - P.val (latticeNode b a)
  have hc (a : BaryIndex d k) : ‖c a‖ ≤ (L : ℝ) * diam S ^ (k+1) :=
    (hP _ (show latticeNode b a ∈ S from by rw [← hb]; exact latticeNode_mem b hk a)).1
  obtain ⟨hv,hd⟩ := lattice_bound b c diam_nonneg L.coe_nonneg hc
    (fun a => ha b S hb hr hshape a x hx)
  have he : (lift b k f).val - P.val = (latticeLift b c).val := lift_sub_polynomial b hk f P
  have hfder : fderiv ℝ (lift b k f).val x - fderiv ℝ P.val x =
      fderiv ℝ (latticeLift b c).val x := by
    rw [← he, fderiv_sub
      ((top_polynomial (lift b k f).property).differentiable (by simp) x)
      ((top_polynomial P.property).differentiable (by simp) x)]
  have hstep {V : Type} [NormedAddCommGroup V] (a b p : V) (n : ℕ)
      (h₁ : ‖a - p‖ ≤ (L : ℝ) * diam S ^ n) (h₂ : ‖b - p‖ ≤ B * diam S ^ n) :
      ‖a - b‖ ≤ ((L : ℝ) + B) * diam S ^ n := by
    calc
      _ = ‖(a - p) - (b - p)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖a-p‖ + ‖b-p‖ := norm_sub_le _ _
      _ ≤ (L : ℝ) * diam S ^ n + B * diam S ^ n := add_le_add h₁ h₂
      _ = _ := by rw [add_mul]
  constructor
  · apply hstep _ _ (P.val x) _ (hP x hx).1
    rw [← Pi.sub_apply,he]
    exact hv
  · apply hstep _ _ (fderiv ℝ P.val x) _ (hP x hx).2
    rw [hfder]
    exact hd

theorem indicator (K : Set (E d)) (hK : IsCompact K) :
    ‖compactIndicatorL2 K hK‖ = Real.sqrt (volume.real K) := by
  have h : ‖compactIndicatorL2 K hK‖ ^ 2 = volume.real K := by
    unfold compactIndicatorL2
    rw [norm_toLp_two_sq_eq_integral]
    have he : (fun x => ‖K.indicator (fun _ : E d => (1:ℝ)) x‖ ^ 2) =
        K.indicator (fun _ : E d => (1:ℝ)) := by
      ext x
      by_cases hx : x ∈ K <;> simp [hx]
    rw [he,integral_indicator hK.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

theorem affine_hessian (Ω : TopologicalSpace.Opens (E d)) (hb : Bornology.IsBounded (Ω : Set (E d)))
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : TestFunction Ω ℝ ⊤) (L : ℝ≥0),
      (∀ x, ‖iteratedFDeriv ℝ 2 (u : E d → ℝ) x‖ ≤ L) →
      ∀ M : ℕ → MappedMesh Ω, Tendsto (fun j => (M j).maxDiameter) atTop (𝓝 0) →
      ∀ K : Set (E d), IsCompact K → K ⊆ (Ω : Set (E d)) →
      tsupport (u : E d → ℝ) ⊆ interior K → (∀ᶠ j in atTop, LocalAffine (M j) K κ) →
      ∀ᶠ j in atTop, ∃ v : H01 Ω, v ∈ ((M j).pkStage 1).V ∧
        (H01_value Ω v : E d → ℝ) =ᵐ[volume] interpolant (M j) 1 u ∧
        ‖H01_gradient Ω (H01_test Ω u - v)‖ ≤
          C * (M j).maxDiameter * Real.sqrt (volume.real (Ω : Set (E d))) * L := by
  obtain ⟨C,hC,hu⟩ := uniform d 1 le_rfl hκ
  refine ⟨C,hC,?_⟩
  intro u L hL M hH K hK hsub hs hl
  have h1 : ContDiff ℝ 1 (u : E d → ℝ) := u.contDiff.of_le (by simp)
  have h2 : ContDiff ℝ 1 (iteratedFDeriv ℝ 1 (u : E d → ℝ)) :=
    u.contDiff.iteratedFDeriv_right (WithTop.coe_le_coe.mpr (show (1 : ℕ∞) + 1 ≤ ⊤ from le_top))
  have hh : LipschitzWith L (iteratedFDeriv ℝ 1 (u : E d → ℝ)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le (h2.differentiable one_ne_zero)
    intro x
    change ‖fderiv ℝ _ x‖ ≤ (L : ℝ)
    rw [norm_fderiv_iteratedFDeriv]
    exact hL x
  filter_upwards [hl,eventually_protected u u.hasCompactSupport K hs M hH] with j hj hp
  obtain ⟨v,hv,hi,hg,_⟩ := one_mesh u (le_refl 1) hj hp (hs.trans interior_subset)
    hK hsub (mul_nonneg hC.le L.coe_nonneg) (hu _ (by simpa using h1) _ hh)
  refine ⟨v,hv,hi,hg.trans ?_⟩
  rw [pow_one,indicator K hK]
  have h := Real.sqrt_le_sqrt (measureReal_mono (μ := volume) hsub hb.measure_lt_top.ne)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (mul_nonneg hC.le L.coe_nonneg)) (max_nonneg _)).trans_eq (by ring)

end RitzPk.CompactInterpolation
end
