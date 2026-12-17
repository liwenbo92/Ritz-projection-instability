import RitzPk.Seeds.PhysicalStrip

/-! Pair the actual full two-triangle calibrated strip lift with every
legal full field. The form is the actual integral of the vertical
physical derivative over the two Euclidean triangles. The same formula
on a permitted refined strip needs the separate vertical telescoping
proof; arbitrary diagonal refinements are not asserted invariant. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Strip
open RitzMain.Analysis.Sobolev Set MeasureTheory Polynomial
open scoped BigOperators ContDiff

def vertical : Plane := point 0 1

def normalDerivative (f : Plane → ℝ) := directional vertical f

theorem point_hasDerivAt (t r : ℝ) : HasDerivAt (point t) vertical r := by
  have he : point t=fun s=>point t 0+s•vertical := by
    funext s; ext i; fin_cases i <;> simp [point,vertical]
  rw [he]
  simpa only [one_smul] using ((hasDerivAt_id' r).smul_const vertical).const_add (point t 0)

theorem normal_continuous {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (normalDerivative f) := by
  have h : ContDiff ℝ 1 f := hf.of_le (by simp)
  exact (h.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem normal_fibre_deriv {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (t r : ℝ) :
    HasDerivAt (fun s=>f (point t s)) (normalDerivative f (point t r)) r :=
  ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (point_hasDerivAt t r))

theorem normal_fibre_integral {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (t a b : ℝ) (hab : a≤b) :
    (∫ r in Icc a b, normalDerivative f (point t r))=f (point t b)-f (point t a) := by
  have hcont : Continuous (fun r=>normalDerivative f (point t r)) :=
    (normal_continuous hf).comp (continuous_iff_continuousAt.mpr fun r=>(point_hasDerivAt t r).continuousAt)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>normal_fibre_deriv hf t r) (hcont.intervalIntegrable a b)

theorem normal_liftLower (k : ℕ) (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) (t r : ℝ) :
    normalDerivative (liftLower k q) (point t r)=(lowPart k q).eval t := by
  have h := normal_fibre_deriv (totalDegree_contDiff (liftLower_mem k hk q hq)) t r
  have h' : HasDerivAt (fun s=>liftLower k q (point t s)) ((lowPart k q).eval t) r := by
    simpa [liftLower] using (hasDerivAt_id' r).mul_const ((lowPart k q).eval t)
  exact h.unique h'

theorem normal_liftUpper (k : ℕ) (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) (t r : ℝ) :
    normalDerivative (liftUpper k q) (point t r)=
      (lowPart k q).eval t+topScale k q*(derivative (legendre k)).eval t := by
  have h := normal_fibre_deriv (totalDegree_contDiff (liftUpper_mem k hk q hq)) t r
  have h₁ := (hasDerivAt_id' r).mul_const ((lowPart k q).eval t)
  have h₂ := (((hasDerivAt_id' r).add_const t).sub_const 1).const_mul (topScale k q)
  have h' : HasDerivAt (fun s=>liftUpper k q (point t s))
      ((lowPart k q).eval t+topScale k q*(derivative (legendre k)).eval t) r := by
    simpa [liftUpper,liftLower] using! h₁.add (h₂.mul_const ((derivative (legendre k)).eval t))
  exact h.unique h'

/-- The exact vertical bilinear pairing in physical volume. -/
def normalPair {k : ℕ} (U V : Field k) : ℝ :=
  (∫ x in lowerTriangle, normalDerivative U.lower.val x*normalDerivative V.lower.val x)+
  (∫ x in upperTriangle, normalDerivative U.upper.val x*normalDerivative V.upper.val x)

theorem normalPair_symm {k : ℕ} (U V : Field k) : normalPair U V=normalPair V U := by
  unfold normalPair; simp only [mul_comm]

theorem normalPair_nonneg {k : ℕ} (V : Field k) : 0≤normalPair V V := by
  apply add_nonneg <;> apply integral_nonneg <;> intro x <;> exact mul_self_nonneg _

theorem moment_eq_setIntegral (p : Polynomial ℝ) : moment p=∫ t in Icc (0:ℝ) 1, p.eval t := by
  rw [moment,intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]

/-- Integrate the lower triangular contribution along actual fibres. -/
theorem calibrated_lower_pair {k : ℕ} (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) (V : Field k) :
    (∫ x in lowerTriangle, normalDerivative (liftLower k q) x*normalDerivative V.lower.val x)=
      moment (lowPart k q*V.diag) := by
  rw [lowerTriangle,region_integral (a := fun _ => 0) (b := fun t => 1-t)
    (f := fun x => normalDerivative (liftLower k q) x*normalDerivative V.lower.val x)
    continuous_const (by fun_prop) (by simp)
    (by intro t ht; linarith [ht.1])
    ((normal_continuous (totalDegree_contDiff (liftLower_mem k hk q hq))).mul
      (normal_continuous (totalDegree_contDiff V.lower.property))),moment_eq_setIntegral]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp_rw [normal_liftLower k hk q hq]
  rw [integral_const_mul,normal_fibre_integral (totalDegree_contDiff V.lower.property) t 0 (1-t) (by linarith [ht.2]),
    V.bottom t ht,sub_zero,← V.diag_eval,Polynomial.eval_mul]

/-- The entire upper contribution. The upper diagonal value is replaced
by the lower one only through the actual whole-diagonal equality. -/
theorem calibrated_upper_pair {k : ℕ} (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) (V : Field k) :
    (∫ x in upperTriangle, normalDerivative (liftUpper k q) x*normalDerivative V.upper.val x)=
      moment ((lowPart k q+C (topScale k q)*derivative (legendre k))*(V.top-V.diag)) := by
  rw [upperTriangle,region_integral (a := fun t => 1-t) (b := fun _ => 1)
    (f := fun x => normalDerivative (liftUpper k q) x*normalDerivative V.upper.val x)
    (by fun_prop) continuous_const
    (by intro t ht; linarith [ht.2]) (by simp)
    ((normal_continuous (totalDegree_contDiff (liftUpper_mem k hk q hq))).mul
      (normal_continuous (totalDegree_contDiff V.upper.property))),moment_eq_setIntegral]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp_rw [normal_liftUpper k hk q hq]
  rw [integral_const_mul,normal_fibre_integral (totalDegree_contDiff V.upper.property) t (1-t) 1 (by linarith [ht.1]),
    ← V.diagonal t ht,← V.diag_eval,← V.top_eval]
  simp

/-- The full physical pairing (6.S3–4) against every full test field. -/
theorem calibrated_normalPair {k : ℕ} (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) (V : Field k) :
    normalPair (calibratedField k hk q hq) V=exactPair k q V.top := by
  unfold normalPair
  change (∫ x in lowerTriangle, normalDerivative (liftLower k q) x*normalDerivative V.lower.val x)+
    (∫ x in upperTriangle, normalDerivative (liftUpper k q) x*normalDerivative V.upper.val x)=_
  rw [calibrated_lower_pair hk q hq V,calibrated_upper_pair hk q hq V,add_mul,moment_add,
    mul_assoc,moment_scale,mul_sub,moment_sub]
  have h := endpointDerivative_pair k hk V.top V.diag V.top_degree V.diag_degree
    V.diag_endpoints.1 V.diag_endpoints.2
  rw [h]
  have he := calibrated_pair_eq_exact k hk q V.top V.top_degree
  linarith only [he]

/-- Difference of full matched fields, still satisfying homogeneous
bottom and complete diagonal. -/
def Field.sub {k : ℕ} (U V : Field k) : Field k where
  lower:=U.lower-V.lower
  upper:=U.upper-V.upper
  bottom:=by intro t ht; change U.lower.val (point t 0)-V.lower.val (point t 0)=0; rw [U.bottom t ht,V.bottom t ht,sub_self]
  diagonal:=by intro t ht; change U.lower.val _-V.lower.val _=U.upper.val _-V.upper.val _; rw [U.diagonal t ht,V.diagonal t ht]

theorem normal_sub {k : ℕ} (p q : totalDegreeSpace 2 k) :
    normalDerivative (p-q).val=normalDerivative p.val-normalDerivative q.val := by
  funext x
  have hp := (totalDegree_contDiff p.property).differentiable (by simp) x
  have hq := (totalDegree_contDiff q.property).differentiable (by simp) x
  unfold normalDerivative directional
  change fderiv ℝ (p.val - q.val) x vertical = _
  rw [(hp.hasFDerivAt.sub hq.hasFDerivAt).fderiv]
  rfl

theorem normalPair_sub_left {k : ℕ} (U V Z : Field k) :
    normalPair (U.sub V) Z=normalPair U Z-normalPair V Z := by
  have hL (A B : Field k) : IntegrableOn (fun x=>normalDerivative A.lower.val x*normalDerivative B.lower.val x) lowerTriangle :=
    ((normal_continuous (totalDegree_contDiff A.lower.property)).mul
      (normal_continuous (totalDegree_contDiff B.lower.property))).continuousOn.integrableOn_compact lower_compact
  have hU (A B : Field k) : IntegrableOn (fun x=>normalDerivative A.upper.val x*normalDerivative B.upper.val x) upperTriangle :=
    ((normal_continuous (totalDegree_contDiff A.upper.property)).mul
      (normal_continuous (totalDegree_contDiff B.upper.property))).continuousOn.integrableOn_compact upper_compact
  unfold normalPair
  change (∫ x in lowerTriangle, normalDerivative (U.lower-V.lower).val x*normalDerivative Z.lower.val x)+
    (∫ x in upperTriangle, normalDerivative (U.upper-V.upper).val x*normalDerivative Z.upper.val x)=_
  simp only [normal_sub,Pi.sub_apply,sub_mul]
  rw [integral_sub (hL U Z) (hL V Z),integral_sub (hU U Z) (hU V Z)]
  ring

/-- Actual all-variation minimality via the difference energy; no
assumption that the minimizer has affine short traces. -/
theorem calibrated_minimum {k : ℕ} (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) (V : Field k)
    (hV : V.top=q) : exactPair k q q≤normalPair V V := by
  let U:=calibratedField k hk q hq
  have hUU : normalPair U U=exactPair k q q := by rw [show U=calibratedField k hk q hq from rfl,
    calibrated_normalPair hk q hq,calibrated_top]
  have hUV : normalPair U V=exactPair k q q := by rw [show U=calibratedField k hk q hq from rfl,
    calibrated_normalPair hk q hq,hV]
  have hVU : normalPair V U=normalPair U V := normalPair_symm V U
  have h := normalPair_nonneg (V.sub U)
  rw [normalPair_sub_left,normalPair_symm V (V.sub U),normalPair_symm U (V.sub U)] at h
  simp only [normalPair_sub_left,hUU,hUV,hVU] at h
  linarith

end RitzPk.Strip
