import RitzPk.Completion.Planar.VelocityTrialInput
import RitzPk.Completion.Planar.ReceiverAmplitude

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ}

/-- The usual first-order Taylor error with a complete-state constant.
The factor one is a conservative replacement for the sharper one-half. -/
theorem stateLine_unit_taylor
    (L : PlanarState k alpha →ₗ[ℝ] totalDegreeSpace 1 k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : PlanarState k alpha, ∀ s ∈ Icc (0:ℝ) 1,
      ∀ t ∈ Icc (0:ℝ) 1,
        |lineValue (L x) t-lineValue (L x) s-
          (t-s)*lineValue (lineDerivative (L x)) s| ≤
            C*Real.sqrt (stateSq x)*|t-s|^2 := by
  obtain ⟨C,hC,hder⟩ := stateLine_unit_lipschitz ((lineDerivativeLinear k).comp L)
  refine ⟨C,hC,?_⟩
  intro x s hs t ht
  let f : ℝ → ℝ := fun z => lineValue (L x) z-lineValue (L x) s-
    (z-s)*lineValue (lineDerivative (L x)) s
  let B : ℝ := C*Real.sqrt (stateSq x)*|t-s|
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have hderiv (z : ℝ) : HasDerivAt f
      (lineValue (lineDerivative (L x)) z-lineValue (lineDerivative (L x)) s) z := by
    have h := ((lineValue_hasDerivAt (L x) z).sub_const (lineValue (L x) s)).sub
      (((hasDerivAt_id' z).sub_const s).mul_const (lineValue (lineDerivative (L x)) s))
    simpa only [one_mul,f] using! h
  have hlocal {a b z : ℝ} (ha : a=min s t) (hb : b=max s t) (hz : z ∈ Icc a b) :
      ‖lineValue (lineDerivative (L x)) z-lineValue (lineDerivative (L x)) s‖ ≤ B := by
    have hzunit : z ∈ Icc (0:ℝ) 1 := by
      rw [ha,hb] at hz
      exact ⟨(le_min hs.1 ht.1).trans hz.1,hz.2.trans (max_le hs.2 ht.2)⟩
    have hdist : |z-s| ≤ |t-s| := by
      rw [ha,hb] at hz
      rcases le_total s t with hst|hts
      · rw [min_eq_left hst,max_eq_right hst] at hz
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr hst)]
        linarith [hz.2]
      · rw [min_eq_right hts,max_eq_left hts] at hz
        rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr hts)]
        linarith [hz.1]
    have h := hder x s hs z hzunit
    change |lineValue (lineDerivative (L x)) z-lineValue (lineDerivative (L x)) s| ≤
      C*Real.sqrt (stateSq x)*|z-s| at h
    rw [Real.norm_eq_abs]
    exact h.trans (mul_le_mul_of_nonneg_left hdist (mul_nonneg hC0 (Real.sqrt_nonneg _)))
  have hs' : s ∈ Icc (min s t) (max s t) := ⟨min_le_left _ _,le_max_left _ _⟩
  have ht' : t ∈ Icc (min s t) (max s t) := ⟨min_le_right _ _,le_max_right _ _⟩
  have h := (convex_Icc (min s t) (max s t)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hderiv z).hasDerivWithinAt) (fun z hz => hlocal rfl rfl hz) hs' ht'
  have hfs : f s=0 := by dsimp [f]; ring
  rw [hfs,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at h
  simpa only [f,B,pow_two,mul_assoc] using h

/-- Both original reference triangles together contain the closed unit
square, so the same compact derivative bound covers horizontal segments. -/
theorem stripPoint_mem_two_cells {t r : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc (0:ℝ) 1) :
    stripPoint t r ∈ stripCell 0 ∪ stripCell 1 := by
  by_cases h : t+r ≤ 1
  · exact Or.inl ⟨ht.1,hr.1,h⟩
  · exact Or.inr ⟨ht.2,hr.2,(le_of_not_ge h)⟩

theorem stripCell_vertical_unit (i : Fin 2) (z : E 2) (hz : z ∈ stripCell i) :
    z 1 ∈ Icc (0:ℝ) 1 := by
  fin_cases i
  · change 0 ≤ z 0 ∧ 0 ≤ z 1 ∧ z 0+z 1 ≤ 1 at hz
    exact ⟨hz.2.1,by linarith [hz.1,hz.2.2]⟩
  · change z 0 ≤ 1 ∧ z 1 ≤ 1 ∧ 1 ≤ z 0+z 1 at hz
    exact ⟨by linarith [hz.1,hz.2.2],hz.2.1⟩

theorem stripPoint_horizontal_hasDerivAt (r t : ℝ) :
    HasDerivAt (fun s : ℝ => stripPoint s r) stripDirectionT t := by
  have he : (fun s : ℝ => stripPoint s r)=
      fun s => stripPoint 0 r+s • stripDirectionT := by
    funext s
    ext i
    fin_cases i <;> simp [stripPoint,stripDirectionT]
  rw [he]
  simpa only [one_smul] using
    ((hasDerivAt_id' t).smul_const stripDirectionT).const_add (stripPoint 0 r)

theorem velocityInputPlane_horizontal_lipschitz
    (L : VelocityTrialInput k alpha →ₗ[ℝ] totalDegreeSpace 2 k) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : VelocityTrialInput k alpha,
      ∀ r ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        |(L w).val (stripPoint t r)-(L w).val (stripPoint s r)| ≤
          C*Real.sqrt (velocityInputSq w)*|t-s| := by
  obtain ⟨C,hC,hbound⟩ := velocityInputPolynomial_compact_bound
    ((trialPlaneDerivativeLinear k stripDirectionT).comp L)
    (stripCell 0 ∪ stripCell 1)
    ((stripCell_isCompact 0).union (stripCell_isCompact 1))
    ⟨stripReferenceVertices 0 0,Or.inl (stripReferenceVertices_mem 0 0)⟩
  refine ⟨C,hC,?_⟩
  intro w r hr s hs t ht
  have hder (z : ℝ) : HasDerivAt (fun y : ℝ => (L w).val (stripPoint y r))
      (directional stripDirectionT (L w).val (stripPoint z r)) z :=
    (((totalDegree_contDiff (L w).property).differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt z (stripPoint_horizontal_hasDerivAt r z)
  have hb (z : ℝ) (hz : z ∈ Icc (0:ℝ) 1) :
      ‖directional stripDirectionT (L w).val (stripPoint z r)‖ ≤
        C*Real.sqrt (velocityInputSq w) := by
    simpa only [LinearMap.comp_apply,trialPlaneDerivativeLinear,Real.norm_eq_abs] using!
      hbound w (stripPoint z r) (stripPoint_mem_two_cells hz hr)
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hder z).hasDerivWithinAt) hb hs ht
  simpa only [Real.norm_eq_abs] using h

/-- The entire deviation polynomial has a horizontal Lipschitz bound
uniform after u,eta and before zeta,epsilon and every complete input. -/
theorem velocityTrialDeviation_horizontal_uniform (hk : 0 < k)
    (strip : FullStripLift k) (alpha u eta : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : Parameters, p.u=u → p.eta=eta →
      ∀ w : VelocityTrialInput k alpha, ∀ e : Fin 4, ∀ i : Fin 2,
      ∀ r ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        |((velocityTrialDeviationLinear hk strip alpha p e w).val i).val (stripPoint t r)-
          ((velocityTrialDeviationLinear hk strip alpha p e w).val i).val (stripPoint s r)| ≤
            C*Real.sqrt (velocityInputSq w)*|t-s| := by
  let q : Parameters := ⟨u,eta,0,0⟩
  have hlocal (a : Fin 4 × Fin 2) := velocityInputPlane_horizontal_lipschitz
    ((stripCellPolynomialLinear k a.2).comp (velocityTrialDeviationLinear hk strip alpha q a.1))
  choose C hC hbound using hlocal
  let B : ℝ := ∑ a : Fin 4 × Fin 2, C a
  have hle (a : Fin 4 × Fin 2) : C a ≤ B :=
    Finset.single_le_sum (fun b _ => le_trans zero_le_one (hC b)) (Finset.mem_univ a)
  refine ⟨B,(hC (0,0)).trans (hle (0,0)),?_⟩
  intro p hu heta w e i r hr s hs t ht
  rw [velocityTrialDeviationLinear_parameter_independence hk strip p q hu heta e]
  exact (hbound (e,i) w r hr s hs t ht).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hle (e,i)) (Real.sqrt_nonneg _)) (abs_nonneg _))

/-- Full coefficient control from a bound on the whole unit edge.
The positive comparison is with the genuine continuous L2 integral. -/
theorem lineCoefficientSq_of_uniform_value_bound (k : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : totalDegreeSpace 1 k) (M : ℝ), 0 ≤ M →
      (∀ t ∈ Icc (0:ℝ) 1, |lineValue f t| ≤ M) → coefficientSq f ≤ C*M^2 := by
  letI := totalDegreeSpace_finiteDimensional 1 k
  have hs : actionSymmetric (lineL2Action k) := lineL2Pair_symm
  have hp : actionPositive (lineL2Action k) := lineL2_positive
  obtain ⟨C,hC,hbound⟩ := action_domination_exists (lineL2Action k)
    (trialLineCoefficientAction k) hs hp
  refine ⟨C,hC,?_⟩
  intro f M hM hvalue
  have hL2 : lineL2Pair f f ≤ M^2 := by
    have h := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
      (((lineValue_continuous f).mul (lineValue_continuous f)).intervalIntegrable 0 1)
      (show IntervalIntegrable (fun _ : ℝ => M^2) volume 0 1 from
        continuous_const.intervalIntegrable _ _)
      (fun t ht => by
        have hv := hvalue t ht
        have hv2 := mul_self_le_mul_self (abs_nonneg (lineValue f t)) hv
        change lineValue f t * lineValue f t ≤ M^2
        simpa only [← pow_two,sq_abs] using hv2)
    simpa only [lineL2Pair,Pi.mul_apply,intervalIntegral.integral_const,sub_zero,one_smul] using h
  have hb := hbound f
  rw [trialLineCoefficientAction_diagonal] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hL2 (le_trans zero_le_one hC))

def lineEndpointRemainder (hk : 0 < k) (f : totalDegreeSpace 1 k) :
    totalDegreeSpace 1 k :=
  f-lineEndpointAffine hk (lineValue f 0) (lineValue f 1)

/-- Subtracting the complete endpoint interpolant of a small error costs
at most a factor two in its whole-edge bound. -/
theorem lineEndpointRemainder_bound (hk : 0 < k)
    (f : totalDegreeSpace 1 k) (a b M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ t ∈ Icc (0:ℝ) 1, |lineValue f t-((1-t)*a+t*b)| ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    |lineValue (lineEndpointRemainder hk f) t| ≤ 2*M := by
  have h0 := hbound 0 ⟨le_rfl,zero_le_one⟩
  have h1 := hbound 1 ⟨zero_le_one,le_rfl⟩
  have hnow := hbound t ht
  simp only [sub_zero,one_mul,zero_mul,add_zero] at h0
  simp only [sub_self,zero_mul,one_mul,zero_add] at h1
  have hweight : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hid : lineValue (lineEndpointRemainder hk f) t=
      (lineValue f t-((1-t)*a+t*b))-
        ((1-t)*(lineValue f 0-a)+t*(lineValue f 1-b)) := by
    change lineValue f t-(lineValue f 0+(lineValue f 1-lineValue f 0)*t)=_
    ring
  rw [hid]
  calc
    _ ≤ |lineValue f t-((1-t)*a+t*b)|+
      |(1-t)*(lineValue f 0-a)+t*(lineValue f 1-b)| := abs_sub _ _
    _ ≤ M+(|(1-t)*(lineValue f 0-a)|+|t*(lineValue f 1-b)|) :=
      add_le_add hnow (abs_add_le _ _)
    _ = M+((1-t)*|lineValue f 0-a|+t*|lineValue f 1-b|) := by
      rw [abs_mul,abs_mul,abs_of_nonneg hweight,abs_of_nonneg ht.1]
    _ ≤ M+((1-t)*M+t*M) :=
      add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left h0 hweight)
        (mul_le_mul_of_nonneg_left h1 ht.1))
    _ = 2*M := by ring

end RitzPk.Completion.Planar
