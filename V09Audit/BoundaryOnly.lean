import RitzPk.ObstacleNecessity

noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set Metric MeasureTheory Filter RitzMain.Analysis.Sobolev RitzMain.Analysis.Poincare
open RitzPk.Completion RitzPk.Completion.Public
open scoped Classical Topology ENNReal NNReal Distributions
local notation "V" => E 2
variable {D : TopologicalSpace.Opens V} {κ L ε : ℝ}

private theorem enclose (hD : Bornology.IsBounded (D : Set V)) (hne : (D : Set V).Nonempty)
    {c : V} {R : ℝ} (hr : 0 ≤ R) (h : frontier (D : Set V) ⊆ closedBall c R) :
    (D : Set V) ⊆ closedBall c R := by
  obtain ⟨y,hy,hm⟩ := hD.isCompact_closure.exists_isMaxOn hne.closure
    (continuous_id.dist (continuous_const (y := c))).continuousOn
  intro x hx
  apply (show dist x c ≤ dist y c from hm (subset_closure hx)).trans
  by_contra! hn
  have hp := hr.trans_lt hn
  have hd : y ∈ (D : Set V) := by
    by_contra hh
    exact (not_le.mpr hn) (h (show y ∈ frontier (D : Set V) from
      ⟨hy,fun hh' => hh (interior_subset hh')⟩))
  obtain ⟨r,hr',hb⟩ := Metric.isOpen_iff.mp D.isOpen y hd
  let a := (r/2)/dist y c
  have ha : 0 < a := by unfold a; positivity
  let z := y + a • (y-c)
  have hz : z ∈ ball y r := by
    rw [mem_ball,dist_eq_norm,show z-y = a • (y-c) by unfold z; abel,norm_smul,
      Real.norm_eq_abs,abs_of_pos ha,← dist_eq_norm]
    exact (div_mul_cancel₀ _ hp.ne').trans_lt (half_lt_self hr')
  have hh : dist z c ≤ dist y c := hm (subset_closure (hb hz))
  rw [dist_eq_norm,show z-c = (1+a) • (y-c) by unfold z;rw [add_smul,one_smul];abel,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← dist_eq_norm] at hh
  nlinarith

/-- The planar Sobolev endpoint gives a common constant on translated balls. -/
private theorem uniform_poincare (R : ℝ) (hr : 0 ≤ R) :
    ∃ P : ℝ, 0 < P ∧ ∀ (D : TopologicalSpace.Opens V) (c : V),
      (D : Set V) ⊆ closedBall c R → ∀ u : H01 D,
      ‖H01_value D u‖ ≤ P * ‖H01_gradient D u‖ := by
  let S := eLpNormLESNormFDerivOneConst (volume : Measure V) 2
  let B := (volume (closedBall (0:V) R)).toNNReal ^ (1/2 : ℝ)
  let C : ℝ≥0 := S * B + 1
  refine ⟨C,by unfold C; positivity,?_⟩
  intro Ω c hc
  have hclosed : IsClosed {q : GraphL2 2 | ‖q.1‖ ≤ (C : ℝ) * ‖q.2‖} :=
    isClosed_le (continuous_fst.norm) (continuous_const.mul continuous_snd.norm)
  have hsub : Set.range (testPairLinear Ω) ⊆
      {q : GraphL2 2 | ‖q.1‖ ≤ (C : ℝ) * ‖q.2‖} := by
    rintro q ⟨φ, rfl⟩
    have hp : NNReal.HolderConjugate (Module.finrank ℝ V) (2 : ℝ≥0) := by
      simpa only [finrank_euclideanSpace_fin, Nat.cast_ofNat] using NNReal.HolderConjugate.two_two
    have hS := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure V)
      (φ.contDiff.of_le (by simp) : ContDiff ℝ 1 φ) φ.hasCompactSupport hp
    have hM := eLpNorm_one_le_measure_factor_mul_eLpNorm_two
      (closedBall c R) isBounded_closedBall (measurable_fderiv ℝ φ).aestronglyMeasurable
      ((test_fderiv_support_subset Ω φ).trans hc)
    rw [show volume (closedBall c R) = volume (closedBall (0:V) R) by
      rw [Measure.addHaar_closedBall _ _ hr, Measure.addHaar_closedBall _ _ hr]] at hM
    have htest : eLpNorm φ 2 volume ≤ (C : ℝ≥0∞) * eLpNorm (gradient φ) 2 volume := by
      rw [eLpNorm_gradient_eq_fderiv]
      have ht : eLpNorm φ 2 volume ≤ (S : ℝ≥0∞) *
          ((B : ℝ≥0∞) * eLpNorm (fderiv ℝ φ) 2 volume) :=
        hS.trans (mul_le_mul_right hM _)
      rw [← mul_assoc,← ENNReal.coe_mul] at ht
      exact ht.trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr
        (le_add_of_nonneg_right zero_le_one)) _)
    have hf := eLpNorm_congr_ae (testPairLinear_value_ae Ω φ) (p := 2)
    have hg := eLpNorm_congr_ae (testPairLinear_gradient_ae Ω φ) (p := 2)
    rw [← hf, ← hg] at htest
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.memLp _).eLpNorm_ne_top) htest
    simpa only [Set.mem_setOf_eq, Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using hreal
  intro u
  exact (hclosed.closure_subset_iff.mpr hsub) u.property

open Inverse

private theorem moving_upper (k : ℕ) (hk : 0 < κ) (R : ℝ) (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : TopologicalSpace.Opens V) (c : V),
      (D : Set V) ⊆ closedBall c R → (D : Set V).Nonempty →
      ∀ (hD : Bornology.IsBounded (D : Set V)) (M : BoundaryFittedMesh D),
      M.ShapeBound κ → 0 < M.minDiameter → ∀ w : TestFunction D ℝ ⊤,
        physicalEssentialSup D (simplicialPkRitz (by decide) D hD k M.complex M.finite_faces
          M.carrier_eq (H01_test D w)) ≤
          ENNReal.ofReal (C*M.minDiameter^(-(1+(2:ℝ)/2))*
            (physicalEssentialSup D (H01_test D w)).toReal) := by
  obtain ⟨C,hC,henergy⟩ := energy_uniform (by decide : 0 < 2) k hk
  obtain ⟨A,hA,hvalue⟩ := value (by decide : 0 < 2) k hk
  obtain ⟨P,hP,hp⟩ := uniform_poincare R hr
  refine ⟨Real.sqrt (A*P^2*(C*(volume.real (closedBall (0:V) R)+1))),by positivity,?_⟩
  intro D c hsub hne hD M hs hμ w
  let v := simplicialPkRitz (by decide) D hD k M.complex M.finite_faces M.carrier_eq (H01_test D w)
  have hv : v ∈ simplicialFullPk D k M.complex :=
    simplicialPkRitz_mem (by decide) D hD k _ M.finite_faces M.carrier_eq _
  have hr : H01_dirichlet D v v = H01_dirichlet D (H01_test D w) v :=
    simplicialPkRitz_variational (by decide) D hD k _ M.finite_faces M.carrier_eq _ ⟨v,hv⟩
  have hfin : physicalEssentialSup D (H01_test D w) ≠ ⊤ := by
    change eLpNorm ((testPairLinear D w).1 : V → ℝ) ∞ (volume.restrict (D : Set (V))) ≠ ⊤
    rw [eLpNorm_congr_ae (ae_restrict_of_ae (testPairLinear_value_ae D w))]
    exact (w.continuous.memLp_of_hasCompactSupport w.hasCompactSupport).2.ne
  have he := henergy (isCompact_closedBall c R) D hsub hne M hs hμ w v _
    ENNReal.toReal_nonneg (source_bound D w hfin) hv hr
  have heq : volume.real (closedBall c R) = volume.real (closedBall (0:V) R) := by
    simp only [Measure.real,Measure.addHaar_closedBall _ _ (show 0 ≤ R by assumption)]
  rw [heq] at he
  have hpi := hp D c hsub v
  rw [physicalEssentialSup,eLpNorm_exponent_top]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hvalue D hne M hs hμ v hv] with x hx
  rw [Real.norm_eq_abs]
  exact norm_algebra hμ ENNReal.toReal_nonneg hA (by positivity) hP (norm_nonneg _) hx hpi he

/-- Appendix E.3 with a boundary correspondence alone. Neither the origin
nor any common ambient ball is prescribed for the computational domains. -/
theorem boundary_obstruction (k N : ℕ)
    {ν Λ γ b C ℓ κ L T : ℝ} (hν : 0 < ν) (hΛ : 0 < Λ) (hγ : 1 < γ)
    (hb : 0 < b) (hC : 0 < C) (hℓ : 0 < ℓ)
    (hk : 0 < κ) (hl : 0 < L) (ht : 0 < T)
    (stages : ∀ J : ℕ, N ≤ J →
      ∃ (D : TopologicalSpace.Opens (E 2)) (hD : Bornology.IsBounded (D : Set (E 2)))
        (M : BoundaryFittedMesh D) (w : TestFunction D ℝ ⊤),
        0 < M.maxDiameter ∧ 0 < M.minDiameter ∧
        Λ*M.maxDiameter^ν ≤ M.minDiameter ∧
        1+|Real.log (M.minDiameter/ℓ)| ≤ C*(1+J) ∧
        L*M.maxDiameter ≤ 1 ∧ Nonempty (BoundaryMatch M κ L (T*M.maxDiameter)) ∧
        physicalEssentialSup D (H01_test D w) = 1 ∧
        ENNReal.ofReal (b*γ^J) ≤ physicalEssentialSup D
          (simplicialPkRitz (by decide) D hD k M.complex M.finite_faces M.carrier_eq
            (H01_test D w))) : False := by
  obtain ⟨B,hB,hu⟩ := moving_upper k hk (L * diam Γ) (mul_nonneg hl.le diam_nonneg)
  apply no_package N (show (0:ℝ) < 1+(2:ℝ)/2 by norm_num) hν hΛ hγ hb hB hC hℓ hk
    (show 0 < 2*L by positivity) ht
  intro J hJ
  obtain ⟨D,hD,M,w,hH,hμ,hg,hlog,hf,⟨P⟩,hw,hr⟩ := stages J hJ
  obtain ⟨Q,hq⟩ := P.localize hl hf
  refine ⟨D,M,hH,hμ,hg,?_,hlog,⟨Q⟩⟩
  have hs := enclose hD Q.ne (mul_nonneg hl.le diam_nonneg) hq
  have hh := hr.trans (hu D Q.center hs Q.ne hD M Q.shape hμ w)
  rw [hw, ENNReal.toReal_one,mul_one] at hh
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh

end RitzPk.Obstacle.Sparse
end
