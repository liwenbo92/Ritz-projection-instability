import RitzPk.Completion.Planar.CollarCalibration
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-!
# Full polynomial reversal for the literal U collar

The U state trace runs r to a, whereas literal frame faces 0 and 1 have
the canonical collar diagonal in the cyclic orientation a to r. Using
the same canonical strip map in the state orientation would change that
diagonal. We retain the mesh and reverse the complete polynomial instead.

The top coefficient, derivative, mismatch, and complete strip action are
all transported. This is not an endpoint-only interchange. The result
does not assert invariance under arbitrary diagonal refinements.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory Polynomial
open scoped BigOperators Classical

variable {k : ℕ}

def lineReverseAffine : E 1 →ᵃ[ℝ] E 1 :=
  AffineMap.const ℝ _ (linePoint 1)-AffineMap.id ℝ (E 1)

@[simp] theorem lineReverseAffine_point (t : ℝ) :
    lineReverseAffine (linePoint t)=linePoint (1-t) := by
  ext i
  rfl

def lineReverse (p : totalDegreeSpace 1 k) : totalDegreeSpace 1 k :=
  ⟨fun x => p.val (lineReverseAffine x),totalDegree_comp_affine p.property lineReverseAffine⟩

@[simp] theorem lineReverse_value (p : totalDegreeSpace 1 k) (t : ℝ) :
    lineValue (lineReverse p) t=lineValue p (1-t) := by
  change p.val (lineReverseAffine (linePoint t))=_
  rw [lineReverseAffine_point]
  rfl

theorem lineReverse_involutive (p : totalDegreeSpace 1 k) : lineReverse (lineReverse p)=p := by
  apply lineValue_injective
  funext t
  simp only [lineReverse_value,sub_sub_cancel]

theorem linePolynomialOf_reverse (p : totalDegreeSpace 1 k) :
    linePolynomialOf (lineReverse p)=(linePolynomialOf p).comp (C 1-X) := by
  apply polynomial_eq_of_all_evaluations
  intro t
  simp only [linePolynomialOf_eval,lineReverse_value,Polynomial.eval_comp,
    Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X]

theorem lineDerivative_reverse (p : totalDegreeSpace 1 k) :
    lineDerivative (lineReverse p)=-lineReverse (lineDerivative p) := by
  apply linePolynomialOf_injective
  rw [linePolynomialOf_derivative,linePolynomialOf_reverse,linePolynomialOf_neg,
    linePolynomialOf_reverse,linePolynomialOf_derivative]
  simp only [Polynomial.derivative_comp,Polynomial.derivative_sub,
    Polynomial.derivative_C,Polynomial.derivative_X,zero_sub,neg_mul,one_mul]

theorem polynomial_reverse_natDegree (p : Polynomial ℝ) :
    (p.comp (C 1-X)).natDegree=p.natDegree := by
  rw [Polynomial.natDegree_comp]
  have he : (C 1-X : Polynomial ℝ)=-(X-C 1) := by ring
  simp only [he,Polynomial.natDegree_neg,Polynomial.natDegree_X_sub_C,mul_one]

theorem polynomial_reverse_top (p : Polynomial ℝ) (hp : p.natDegree ≤ k) :
    (p.comp (C 1-X)).coeff k=(-1:ℝ)^k*p.coeff k := by
  by_cases h : p.natDegree=k
  · have hn : (C 1-X : Polynomial ℝ).natDegree=1 := by
      have he : (C 1-X : Polynomial ℝ)=-(X-C 1) := by ring
      simp only [he,Polynomial.natDegree_neg,Polynomial.natDegree_X_sub_C]
    have hl : (C 1-X : Polynomial ℝ).leadingCoeff=-1 := by
      have he : (C 1-X : Polynomial ℝ)=-(X-C 1) := by ring
      simp only [he,Polynomial.leadingCoeff_neg,Polynomial.leadingCoeff_X_sub_C]
    have hcomp : (p.comp (C 1-X)).natDegree=k := (polynomial_reverse_natDegree p).trans h
    calc
      _ = (p.comp (C 1-X)).leadingCoeff := by rw [Polynomial.leadingCoeff,hcomp]
      _ = p.leadingCoeff*(-1:ℝ)^k := by
        rw [Polynomial.leadingCoeff_comp (by omega : (C 1-X : Polynomial ℝ).natDegree ≠ 0),hl,h]
      _ = _ := by rw [Polynomial.leadingCoeff,h]; ring
  · have hlt : p.natDegree<k := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((polynomial_reverse_natDegree p).trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt hlt,mul_zero]

theorem lineReverse_top (p : totalDegreeSpace 1 k) :
    lineTopCoefficient k (lineReverse p)=(-1:ℝ)^k*lineTopCoefficient k p := by
  rw [← linePolynomialOf_top,← linePolynomialOf_top,linePolynomialOf_reverse]
  exact polynomial_reverse_top _ (linePolynomialOf_degree p)

theorem lineL2Pair_reverse (p q : totalDegreeSpace 1 k) :
    lineL2Pair (lineReverse p) (lineReverse q)=lineL2Pair p q := by
  unfold lineL2Pair
  simp_rw [lineReverse_value]
  simpa only [sub_self,sub_zero] using!
    (intervalIntegral.integral_comp_sub_left
      (a := (0:ℝ)) (b := 1) (fun t => lineValue p t*lineValue q t) 1)

theorem lineL2Pair_reverse_derivative (p q : totalDegreeSpace 1 k) :
    lineL2Pair (lineDerivative (lineReverse p)) (lineDerivative (lineReverse q))=
      lineL2Pair (lineDerivative p) (lineDerivative q) := by
  rw [lineDerivative_reverse,lineDerivative_reverse]
  have hn (a b : totalDegreeSpace 1 k) : lineL2Pair (-a) (-b)=lineL2Pair a b := by
    unfold lineL2Pair
    apply intervalIntegral.integral_congr
    intro t ht
    change (-lineValue a t)*(-lineValue b t)=_
    ring
  rw [hn,lineL2Pair_reverse]

theorem stripPair_reverse (p q : totalDegreeSpace 1 k) :
    stripPair k (lineReverse p) (lineReverse q)=stripPair k p q := by
  have hs : ((-1:ℝ)^k)^2=1 := by rw [← pow_mul,mul_comm k 2,pow_mul]; norm_num
  change lineL2Pair (lineReverse p) (lineReverse q)+
    stripCoefficient k*lineTopCoefficient k (lineReverse p)*
      lineTopCoefficient k (lineReverse q)=_
  rw [lineL2Pair_reverse,lineReverse_top,lineReverse_top]
  change lineL2Pair p q+stripCoefficient k*((-1:ℝ)^k*lineTopCoefficient k p)*
    ((-1:ℝ)^k*lineTopCoefficient k q)=
    lineL2Pair p q+stripCoefficient k*lineTopCoefficient k p*lineTopCoefficient k q
  calc
    _ = lineL2Pair p q+stripCoefficient k*((-1:ℝ)^k)^2*
        lineTopCoefficient k p*lineTopCoefficient k q := by ring
    _ = _ := by rw [hs]; ring

/-- Reversing the full endpoint velocity and replacing the material
center a by 1-a gives exactly the reversed original mismatch. -/
theorem materialStripMismatch_reverse (hk : 0 < k) (a : ℝ)
    (p d : totalDegreeSpace 1 k) :
    materialStripMismatch hk (1-a) (lineReverse p) (lineReverse d)=
      lineReverse (materialStripMismatch hk a p d) := by
  apply lineValue_injective
  funext t
  have hd : lineValue (lineDerivative (lineReverse p)) t=
      -lineValue (lineDerivative p) (1-t) := by
    rw [lineDerivative_reverse]
    change -lineValue (lineReverse (lineDerivative p)) t=_
    rw [lineReverse_value]
  rw [materialStripMismatch_value,hd]
  simp only [lineReverse_value,materialStripMismatch_value]
  change lineValue d (1-t)+(t-(1-a))*(-lineValue (lineDerivative p) (1-t))=
    lineValue d (1-t)+((1-t)-a)*lineValue (lineDerivative p) (1-t)
  ring

theorem collarAction_reverse (hk : 0 < k) (a h : ℝ)
    (p d : totalDegreeSpace 1 k) :
    h*lineL2Pair (lineDerivative (lineReverse p)) (lineDerivative (lineReverse p))+
      h⁻¹*stripPair k (materialStripMismatch hk (1-a) (lineReverse p) (lineReverse d))
        (materialStripMismatch hk (1-a) (lineReverse p) (lineReverse d))=
    h*lineL2Pair (lineDerivative p) (lineDerivative p)+
      h⁻¹*stripPair k (materialStripMismatch hk a p d) (materialStripMismatch hk a p d) := by
  rw [lineL2Pair_reverse_derivative,materialStripMismatch_reverse,stripPair_reverse]

end RitzPk.Completion.Planar
