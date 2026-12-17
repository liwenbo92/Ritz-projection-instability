import RitzPk.Seeds.StripNormalCalibration
import RitzPk.Seeds.TangentialPackets
import RitzPk.Polynomial.DerivativeDegree
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Determinant

/-! P31 §6.1, actual full two-triangle normal strip form. Work on the
physical Euclidean space E 2 and Lebesgue volume, not the coefficient
norm of an artificial strip. The two cells use the entire P_k spaces
and one whole diagonal. The permitted refinement extension and the
singular physical collar limit are separate later steps. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Strip
open RitzMain.Analysis.Sobolev Set MeasureTheory Polynomial
open scoped BigOperators Topology

abbrev Plane := E 2

def toProd : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))

theorem toProd_preserving : MeasurePreserving toProd volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))

def point (t r : ℝ) : Plane := WithLp.toLp 2 ![t,r]
@[simp] theorem point_x (t r : ℝ) : point t r 0=t := rfl
@[simp] theorem point_y (t r : ℝ) : point t r 1=r := rfl
@[simp] theorem toProd_symm_apply (t r : ℝ) : toProd.symm (t,r)=point t r := by
  ext i; fin_cases i <;> rfl

theorem point_continuous : Continuous (fun z : ℝ × ℝ => point z.1 z.2) := by
  unfold point; fun_prop

def region (a b : ℝ → ℝ) : Set (ℝ × ℝ) := {z | z.1∈Icc 0 1 ∧ z.2∈Icc (a z.1) (b z.1)}
def physicalRegion (a b : ℝ → ℝ) : Set Plane := toProd.symm '' region a b

theorem region_closed {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) : IsClosed (region a b) := by
  exact (isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_le (ha.comp continuous_fst) continuous_snd).inter
      (isClosed_le continuous_snd (hb.comp continuous_fst)))

theorem region_compact {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h0 : ∀ t ∈ Icc (0:ℝ) 1, 0≤a t) (h1 : ∀ t ∈ Icc (0:ℝ) 1, b t≤1) : IsCompact (region a b) := by
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (region_closed ha hb)
  intro z hz
  exact ⟨hz.1,(h0 z.1 hz.1).trans hz.2.1,hz.2.2.trans (h1 z.1 hz.1)⟩

theorem physicalRegion_compact {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h0 : ∀ t ∈ Icc (0:ℝ) 1, 0≤a t) (h1 : ∀ t ∈ Icc (0:ℝ) 1, b t≤1) : IsCompact (physicalRegion a b) :=
  (region_compact ha hb h0 h1).image (point_continuous.congr (by rintro ⟨t,r⟩; exact (toProd_symm_apply t r).symm))

/-- Fubini on actual triangular regions. This is the same indicator
slicing argument as the trusted ordered-simplex volume proof, now for
arbitrary continuous integrands on the bounded regions. -/
theorem region_integral {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h0 : ∀ t∈Icc (0:ℝ) 1, 0≤a t) (h1 : ∀ t∈Icc (0:ℝ) 1, b t≤1)
    {f : Plane → ℝ} (hf : Continuous f) :
    (∫ x in physicalRegion a b, f x) = ∫ t in Icc (0:ℝ) 1, ∫ r in Icc (a t) (b t), f (point t r) := by
  rw [physicalRegion,toProd_preserving.symm.setIntegral_image_emb toProd.symm.measurableEmbedding]
  let g : ℝ × ℝ → ℝ := fun z => f (point z.1 z.2)
  have hg : Continuous g := hf.comp point_continuous
  have hm := (region_closed ha hb).measurableSet
  have hi : IntegrableOn g (region a b) volume := hg.continuousOn.integrableOn_compact (region_compact ha hb h0 h1)
  have hslice (t : ℝ) : (∫ r : ℝ, (region a b).indicator g (t,r)) =
      (Icc (0:ℝ) 1).indicator (fun t => ∫ r in Icc (a t) (b t), g (t,r)) t := by
    by_cases ht : t∈Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem ht,← integral_indicator measurableSet_Icc]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun r => by
        dsimp only
        by_cases hr : r∈Icc (a t) (b t)
        · rw [Set.indicator_of_mem (show (t,r)∈region a b from ⟨ht,hr⟩),Set.indicator_of_mem hr]
        · rw [Set.indicator_of_notMem (show (t,r)∉region a b from fun h => hr h.2),Set.indicator_of_notMem hr]
    · rw [Set.indicator_of_notMem ht]
      have hz : (fun r : ℝ => (region a b).indicator g (t,r))=fun _=>0 := by
        funext r; exact Set.indicator_of_notMem (show (t,r)∉region a b from fun h => ht h.1) g
      rw [hz,integral_zero]
  change (∫ z in region a b, g z)=_
  rw [← integral_indicator hm]
  change (∫ z : ℝ × ℝ, (region a b).indicator g z ∂((volume:Measure ℝ).prod volume))=_
  rw [integral_prod _ (hi.integrable_indicator hm)]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Icc]

def lowerTriangle : Set Plane := physicalRegion (fun _=>0) (fun t=>1-t)
def upperTriangle : Set Plane := physicalRegion (fun t=>1-t) (fun _=>1)

theorem lower_compact : IsCompact lowerTriangle :=
  physicalRegion_compact continuous_const (continuous_const.sub continuous_id) (by simp) (by intro t ht; linarith [ht.1])
theorem upper_compact : IsCompact upperTriangle :=
  physicalRegion_compact (continuous_const.sub continuous_id) continuous_const
    (by intro t ht; linarith [ht.2]) (by simp)

/-- Full cell functions: agreement is required on the whole original
diagonal and there are no imposed short traces. The top polynomial is
read from the upper cell, not from a nodal sample. -/
structure Field (k : ℕ) where
  (lower upper : totalDegreeSpace 2 k)
  bottom : ∀ t∈Icc (0:ℝ) 1, lower.val (point t 0)=0
  diagonal : ∀ t∈Icc (0:ℝ) 1, lower.val (point t (1-t))=upper.val (point t (1-t))

def readLine {k : ℕ} (p : totalDegreeSpace 2 k) (a b : Plane) : Polynomial ℝ :=
  linePolynomial ((polynomialEvalEquiv 2 k).symm p) a b

theorem readLine_eval {k : ℕ} (p : totalDegreeSpace 2 k) (a b : Plane) (t : ℝ) :
    (readLine p a b).eval t=p.val (a+t•b) := by
  rw [readLine,linePolynomial_eval]
  exact congrArg (fun f : totalDegreeSpace 2 k => f.val (a+t•b))
    ((polynomialEvalEquiv 2 k).apply_symm_apply p)

theorem readLine_degree {k : ℕ} (p : totalDegreeSpace 2 k) (a b : Plane) :
    (readLine p a b).natDegree≤k := linePolynomial_natDegree_le _ _ _

def Field.top {k : ℕ} (V : Field k) : Polynomial ℝ := readLine V.upper (point 0 1) (point 1 0)
def Field.diag {k : ℕ} (V : Field k) : Polynomial ℝ := readLine V.lower (point 0 1) (point 1 (-1))

theorem Field.top_eval {k : ℕ} (V : Field k) (t : ℝ) : V.top.eval t=V.upper.val (point t 1) := by
  rw [Field.top,readLine_eval]; apply congrArg V.upper.val; ext i; fin_cases i <;> simp [point]
theorem Field.diag_eval {k : ℕ} (V : Field k) (t : ℝ) : V.diag.eval t=V.lower.val (point t (1-t)) := by
  rw [Field.diag,readLine_eval]; apply congrArg V.lower.val; ext i; fin_cases i <;> simp [point] <;> ring

theorem Field.top_degree {k : ℕ} (V : Field k) : V.top.natDegree≤k := readLine_degree _ _ _
theorem Field.diag_degree {k : ℕ} (V : Field k) : V.diag.natDegree≤k := readLine_degree _ _ _
theorem Field.diag_endpoints {k : ℕ} (V : Field k) : V.diag.eval 0=V.top.eval 0 ∧ V.diag.eval 1=0 := by
  constructor
  · rw [V.diag_eval,V.top_eval]
    simpa using V.diagonal 0 (by norm_num)
  · rw [V.diag_eval]
    simpa using V.bottom 1 (by norm_num)

/-- Embed a whole univariate polynomial in the first coordinate of the
actual Euclidean plane. The degree bound follows from its finite sum of
monomials, so both of the calibrated lifts below are full P_k fields. -/
theorem eval_first_mem (p : Polynomial ℝ) (n : ℕ) (hp : p.natDegree≤n) :
    (fun x : Plane => p.eval (x 0))∈totalDegreeSpace 2 n := by
  have he : p=∑ j∈Finset.range (n+1), C (p.coeff j)*X^j := by
    ext j
    by_cases h : j<n+1
    · simp [Polynomial.coeff_sum,Polynomial.coeff_C_mul_X_pow,h,Finset.mem_range]
    · simp [Polynomial.coeff_sum,Polynomial.coeff_C_mul_X_pow,h,Finset.mem_range,
        coeff_eq_zero_of_natDegree_lt (show p.natDegree<j by omega)]
  have hf : (fun x : Plane => p.eval (x 0))=∑ j∈Finset.range (n+1), p.coeff j • ((fun x : Plane => x 0)^j) := by
    funext x; conv_lhs => rw [he]
    simp [Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_pow,Finset.sum_apply,smul_eq_mul]
  rw [hf]; apply Submodule.sum_mem; intro j hj
  apply (totalDegreeSpace 2 n).smul_mem
  apply totalDegreeSpace_mono (by simpa using Finset.mem_range.mp hj)
  simpa using totalDegree_pow_mem (coordinate_mem 2 (0:Fin 2)) j

def liftLower (k : ℕ) (q : Polynomial ℝ) (x : Plane) : ℝ := x 1*(lowPart k q).eval (x 0)
def liftUpper (k : ℕ) (q : Polynomial ℝ) (x : Plane) : ℝ :=
  liftLower k q x+topScale k q*(x 1+x 0-1)*(derivative (legendre k)).eval (x 0)

theorem liftLower_mem (k : ℕ) (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) :
    liftLower k q∈totalDegreeSpace 2 k := by
  have h := totalDegree_mul_mem (coordinate_mem 2 (1:Fin 2))
    (eval_first_mem _ _ (lowPart_degree k hk q hq))
  rw [show 1+(k-1)=k by omega] at h
  exact h

theorem liftUpper_mem (k : ℕ) (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) :
    liftUpper k q∈totalDegreeSpace 2 k := by
  apply (totalDegreeSpace 2 k).add_mem (liftLower_mem k hk q hq)
  have hD : (derivative (legendre k)).natDegree≤k-1 := (derivN_degree_le (legendre k) 1).trans (Nat.sub_le_sub_right (legendre_degree_le k) 1)
  have hA : (fun x : Plane => x 1+x 0-1)∈totalDegreeSpace 2 1 :=
    (totalDegreeSpace 2 1).sub_mem ((totalDegreeSpace 2 1).add_mem (coordinate_mem 2 1) (coordinate_mem 2 0)) (const_mem 2 1 1)
  have hp := totalDegree_mul_mem hA (eval_first_mem _ _ hD)
  have h := (totalDegreeSpace 2 k).smul_mem (topScale k q) (by simpa [show 1+(k-1)=k by omega] using hp)
  simp only [mul_assoc]
  exact h

/-- The exact legal minimizer candidate, with no constrained short edges. -/
def calibratedField (k : ℕ) (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) : Field k where
  lower := ⟨liftLower k q,liftLower_mem k hk q hq⟩
  upper := ⟨liftUpper k q,liftUpper_mem k hk q hq⟩
  bottom := by intro t ht; simp [liftLower]
  diagonal := by intro t ht; simp [liftUpper,show 1-t+t-1=0 by ring]

theorem calibrated_top (k : ℕ) (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) :
    (calibratedField k hk q hq).top=q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have h : ∀ t : ℝ, (calibratedField k hk q hq).top.eval t=q.eval t := by
    intro t; rw [Field.top_eval]
    have he := congrArg (Polynomial.eval t) (lowPart_reconstruct k q)
    simpa [calibratedField,liftUpper,liftLower,endpointOne,mul_assoc] using he
  exact Set.infinite_univ.mono (fun t _ => h t)

theorem calibrated_short_zero (k : ℕ) (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) (r : ℝ) :
    (calibratedField k hk q hq).lower.val (point 0 r)=r*q.eval 0 := by
  simp [calibratedField,liftLower,lowPart,endpointOne]

theorem calibrated_short_one (k : ℕ) (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) (r : ℝ) :
    (calibratedField k hk q hq).upper.val (point 1 r)=r*q.eval 1 := by
  have h := congrArg (Polynomial.eval (1:ℝ)) (lowPart_reconstruct k q)
  simp [calibratedField,liftUpper,liftLower,endpointOne] at h ⊢
  rw [← h]
  ring

end RitzPk.Strip
