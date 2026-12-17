import RitzPk.CompactInterpolationTaylor
import RitzPk.Completion.Core.PolynomialNodalTaylor

/-!
# High-order interpolation on a physical affine simplex

The constants depend on the dimension, degree, physical shape bound and
the highest-derivative Lipschitz constant of the test function. Neither a
reference normalization nor any chart derivative appears in the bounds.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.CompactInterpolation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric Completion.PolynomialNodal
open scoped Classical NNReal Distributions

variable {d k : ℕ} {κ : ℝ} {S : Set (E d)} {f : E d → ℝ}

/-- Bound the physical cardinal functions and their scaled derivatives
uniformly over the shape class. -/
theorem cardinal_constants (d k : ℕ) (hκ : 0 < κ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (b : AffineBasis (Fin (d+1)) ℝ (E d)) (S : Set (E d)),
      convexHull ℝ (range b) = S → 0 < physicalInradius S →
      diam S / physicalInradius S ≤ κ →
      ∀ a : BaryIndex d k, ∀ x ∈ S,
        ‖(latticeCardinal b a).val x‖ ≤ A ∧
        ‖fderiv ℝ (latticeCardinal b a).val x‖ * diam S ≤ A := by
  obtain ⟨A,hA,hval⟩ := exists_cardinalModel_value_bound d k
  obtain ⟨B,hB,hder⟩ := exists_cardinalModel_bound d k
  refine ⟨A + B * (((d+1 : ℕ) : ℝ) * κ), by positivity, ?_⟩
  intro b S hb hr hshape a x hx
  have hxb : x ∈ convexHull ℝ (range b) := by rwa [hb]
  constructor
  · rw [Real.norm_eq_abs]
    exact (latticeCardinal_value_le hval b a hxb).trans (le_add_of_nonneg_right (by positivity))
  · have hcoord : ‖barycentricDerivative b‖ * diam S ≤ ((d+1 : ℕ) : ℝ) * κ := by
      have hs := sum_coordDerivative_mul_diam_le_of_shape b (Γ := κ)
        (by rwa [hb]) (by rwa [hb])
      rw [hb,Fintype.card_fin] at hs
      exact (mul_le_mul_of_nonneg_right (barycentricDerivative_norm_le b) diam_nonneg).trans hs
    rw [latticeCardinal_fderiv]
    refine le_trans ?_ (le_add_of_nonneg_left hA.le)
    have hd := (ContinuousLinearMap.opNorm_comp_le
      (fderiv ℝ (cardinalModel d k a) (barycentricMap b x)) (barycentricDerivative b)).trans
        (mul_le_mul_of_nonneg_right (hder a _ (barycentric_mem_cube b hxb)) (norm_nonneg _))
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hd diam_nonneg).trans
      (by rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left hcoord hB.le)

theorem lattice_bound (b : AffineBasis (Fin (d+1)) ℝ (E d)) (c : BaryIndex d k → ℝ)
    {x : E d} {h A L : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L)
    (hc : ∀ a, ‖c a‖ ≤ L * h ^ (k+1))
    (hcard : ∀ a : BaryIndex d k, ‖(latticeCardinal b a).val x‖ ≤ A ∧
      ‖fderiv ℝ (latticeCardinal b a).val x‖ * h ≤ A) :
    ‖(latticeLift b c).val x‖ ≤ (Fintype.card (BaryIndex d k) : ℝ) * A * L * h ^ (k+1) ∧
    ‖fderiv ℝ (latticeLift b c).val x‖ ≤ (Fintype.card (BaryIndex d k) : ℝ) * A * L * h ^ k := by
  constructor
  · have he : (latticeLift b c).val x = ∑ a, c a * (latticeCardinal b a).val x := by
      change (∑ a, c a • latticeCardinal b a : totalDegreeSpace d k).val x = _
      simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [he]
    calc
      _ ≤ ∑ a, ‖c a * (latticeCardinal b a).val x‖ := norm_sum_le _ _
      _ ≤ ∑ _a : BaryIndex d k, (L * h ^ (k+1)) * A := by
        apply Finset.sum_le_sum
        intro a _
        rw [norm_mul]
        exact mul_le_mul (hc a) (hcard a).1 (norm_nonneg _) (by positivity)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  · rw [latticeLift_fderiv]
    calc
      _ ≤ ∑ a, ‖c a • fderiv ℝ (latticeCardinal b a).val x‖ := norm_sum_le _ _
      _ ≤ ∑ _a : BaryIndex d k, (L * h ^ k) * A := by
        apply Finset.sum_le_sum
        intro a _
        rw [norm_smul]
        calc
          _ ≤ (L * h ^ (k+1)) * ‖fderiv ℝ (latticeCardinal b a).val x‖ :=
            mul_le_mul_of_nonneg_right (hc a) (norm_nonneg _)
          _ = (L * h ^ k) * (‖fderiv ℝ (latticeCardinal b a).val x‖ * h) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hcard a).2 (by positivity)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

/-- The complete lattice reproduces the Taylor polynomial on the
entire affine span. Thus only the Taylor remainder is lifted. -/
theorem lift_sub_polynomial (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hk : 1 ≤ k) (f : E d → ℝ) (P : totalDegreeSpace d k) :
    (lift b k f).val - P.val =
      (latticeLift b (fun a : BaryIndex d k => f (latticeNode b a) - P.val (latticeNode b a))).val := by
  have he : lift b k f - P =
      latticeLift b ((fun a : BaryIndex d k => f (latticeNode b a)) - latticeEval b P) := by
    rw [map_sub,lattice_reproduce b hk]
    rfl
  exact congrArg (fun Q : totalDegreeSpace d k => Q.val) he

/-- A simultaneous local estimate, uniform in the simplex. -/
def CellEstimate (k : ℕ) (f : E d → ℝ) (κ C : ℝ) : Prop :=
  ∀ (b : AffineBasis (Fin (d+1)) ℝ (E d)) (S : Set (E d)),
    convexHull ℝ (range b) = S → Bornology.IsBounded S →
    0 < physicalInradius S → diam S / physicalInradius S ≤ κ →
    ∀ x ∈ S, ‖f x - (lift b k f).val x‖ ≤ C * diam S ^ (k+1) ∧
      ‖fderiv ℝ f x - fderiv ℝ (lift b k f).val x‖ ≤ C * diam S ^ k

theorem cell_estimate (hk : 1 ≤ k) (hf : ContDiff ℝ k f)
    {L : ℝ≥0} (hL : LipschitzWith L (iteratedFDeriv ℝ k f)) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ CellEstimate k f κ C := by
  obtain ⟨A,hA,ha⟩ := cardinal_constants d k hκ
  let B := (Fintype.card (BaryIndex d k) : ℝ) * A * (L : ℝ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨1 + ((L : ℝ) + B), by positivity, ?_⟩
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
      ‖a - b‖ ≤ (1 + ((L : ℝ) + B)) * diam S ^ n := by
    calc
      _ = ‖(a - p) - (b - p)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖a-p‖ + ‖b-p‖ := norm_sub_le _ _
      _ ≤ (L : ℝ) * diam S ^ n + B * diam S ^ n := add_le_add h₁ h₂
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (pow_nonneg diam_nonneg _)
  constructor
  · apply hstep _ _ (P.val x) _ (hP x hx).1
    rw [← Pi.sub_apply,he]
    exact hv
  · apply hstep _ _ (fderiv ℝ P.val x) _ (hP x hx).2
    rw [hfder]
    exact hd

theorem test_cell_estimate {Ω : TopologicalSpace.Opens (E d)} (u : TestFunction Ω ℝ ⊤)
    (hk : 1 ≤ k) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ CellEstimate k (u : E d → ℝ) κ C := by
  obtain ⟨L,hL⟩ := highest_lipschitz u k
  exact cell_estimate hk
    (u.contDiff.of_le (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top))) hL hκ

end RitzPk.CompactInterpolation
