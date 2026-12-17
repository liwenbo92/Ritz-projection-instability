import RitzPk.WedgeV9Domain
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge.Global
open Polynomial Set Filter Completion Metric
open scoped Topology BigOperators RealInnerProductSpace Classical
variable {q N : ℕ} {a h x : ℝ} {f g : ℝ → ℝ}

def level (g : ℝ → ℝ) (b : Bool) (X : Space) :=
  (if b then X 1 - g (X 0) else g (X 0) - X 1) - X 2

theorem normal_grad (hg : ContDiff ℝ 1 g) (b : Bool) (X : Space) :
    gradient (level g b) X = raw (deriv g (X 0)) b := by
  let L (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have h0 := (hg.differentiable one_ne_zero (X 0)).hasDerivAt.comp_hasFDerivAt X
    ((L 0).hasFDerivAt (x := X))
  have h1 := (L 1).hasFDerivAt (x := X)
  have h2 := (L 2).hasFDerivAt (x := X)
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  cases b
  · rw [show fderiv ℝ (level g false) X = _ from ((h0.sub h1).sub h2).fderiv]
    simp [L,raw,vec,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
    ring
  · rw [show fderiv ℝ (level g true) X = _ from ((h1.sub h0).sub h2).fderiv]
    simp [L,raw,vec,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_succ]
    ring

theorem outward (hf : Continuous f) (hg : ContDiff ℝ 1 g)
    {c : ℝ} (hi : Ioo a c ⊆ Ioo (0:ℝ) (1/2)) (he : EqOn f g (Ioo a c))
    (Y : ℝ × ℝ) (hx : Y.1 ∈ Ioo a c) (ht : Y.2 ≠ 0) (hu : |Y.2| < 1) :
    IsOutwardNormal (Wedge hf) (patch f Y) (projectedNormal g Y) := by
  let b := decide (0 < Y.2)
  let U := {X : Space | X 0 ∈ Ioo a c ∧ X 2 < 1 ∧ 0 <
    (if b then X 1 - g (X 0) else g (X 0) - X 1)}
  let A := Real.sqrt ((deriv g Y.1)^2+2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(unit_properties _ _).1,U,level g b,A,?_,⟨hx,hu,?_⟩,?_,?_,hA,?_,?_⟩
  · refine (isOpen_Ioo.preimage (by fun_prop : Continuous fun X : Space => X 0)).inter
      ((isOpen_lt (by fun_prop : Continuous fun X : Space => X 2) continuous_const).inter
        (isOpen_lt (continuous_const (y := (0:ℝ))) (show Continuous fun X : Space => (if b then X 1 - g (X 0) else g (X 0) - X 1) from ?_)))
    have := hg.continuous
    by_cases hb : b = true <;> simp [hb] <;> fun_prop
  · change 0 < if b then f Y.1 + Y.2 - g Y.1 else g Y.1 - (f Y.1 + Y.2)
    rw [he hx]
    rcases ht.lt_or_gt with h|h <;> simp [b,h,not_lt.mpr h.le]
  · apply ContDiff.contDiffOn
    unfold level
    by_cases hb : b = true <;> simp [hb] <;> fun_prop
  · change (if b then f Y.1 + Y.2 - g Y.1 else g Y.1 - (f Y.1 + Y.2)) - |Y.2| = 0
    rw [he hx]
    rcases ht.lt_or_gt with h|h
    · simp [b,not_lt.mpr h.le,abs_of_neg h]
    · simp [b,h,abs_of_pos h]
  · rintro X ⟨hX,hz,hs⟩
    change X 0 ∈ Ioo (0:ℝ) (1/2) ∧ |X 1 - f (X 0)| < X 2 ∧ X 2 < 1 ↔ _
    rw [he hX,level,abs_lt]
    simp only [hi hX,hz,true_and,and_true]
    by_cases hb : b = true <;> simp [hb] at hs ⊢ <;> grind
  · rw [normal_grad hg]
    change raw (deriv g Y.1) b = A • (A⁻¹ • raw (deriv g Y.1) b)
    rw [smul_inv_smul₀ hA.ne']
end RitzPk.FitV8.Edge.Global
