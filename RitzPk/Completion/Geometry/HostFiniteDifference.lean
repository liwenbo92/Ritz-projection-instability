import RitzPk.Completion.Geometry.HostChartTransport
import RitzPk.Completion.Geometry.HostSmoothing
import Mathlib.MeasureTheory.Group.Integral

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Metric Filter
open scoped NNReal ENNReal Distributions Topology

variable {d : ℕ}

/-- Extend one actual inverse coordinate, retaining its bound on the
whole closed physical cell. The extension is a scalar function only. -/
theorem exists_inverse_coordinate_extension (T : MappedCell d) {L : ℝ}
    (hL : ClosedCellBiLipschitz T L) (i : Fin d) :
    ∃ g : E d → ℝ, LipschitzWith ⟨L,hL.1.le⟩ g ∧
      EqOn (fun x => T.inverse x i) g T.cell := by
  have hi : LipschitzOnWith ⟨L,hL.1.le⟩ (fun x => T.inverse x i) T.cell := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hc : |T.inverse x i-T.inverse y i| ≤ ‖T.inverse x-T.inverse y‖ := by
      simpa only [Real.norm_eq_abs,PiLp.sub_apply] using
        PiLp.norm_apply_le (T.inverse x-T.inverse y) i
    rw [Real.dist_eq]
    exact hc.trans (by simpa only [dist_eq_norm] using
      (closedCell_inverse_lipschitz T hL).dist_le_mul x hx y hy)
  exact hi.extend_real

def forwardDifference (g : E d → ℝ) (t : E d) : E d → ℝ :=
  fun x => g (x+t)-g x

def cutoffDifference (χ g : E d → ℝ) (t : E d) : E d → ℝ :=
  fun x => (χ x)^2 * forwardDifference g t x

/-- The order is fixed: f(x-t)-f(x). This is the order giving the
positive square in the later physical Dirichlet identity. -/
def backwardDifference (f : E d → ℝ) (t : E d) : E d → ℝ :=
  fun x => f (x-t)-f x

def localizedDifference (χ g : E d → ℝ) (t : E d) : E d → ℝ :=
  backwardDifference (cutoffDifference χ g t) t

theorem translated_lipschitz {g : E d → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (t : E d) :
    LipschitzWith L (fun x => g (x+t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_add_right] using hg.dist_le_mul (x+t) (y+t)

theorem forwardDifference_lipschitz {g : E d → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (t : E d) :
    LipschitzWith (L+L) (forwardDifference g t) :=
  (translated_lipschitz hg t).sub hg

theorem forwardDifference_bound {g : E d → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (t x : E d) :
    |forwardDifference g t x| ≤ (L : ℝ)*‖t‖ := by
  simpa only [forwardDifference,Real.norm_eq_abs,add_sub_cancel_left] using
    hg.norm_sub_le (x+t) x

/-- An explicit bounded-product estimate avoids imposing boundedness
on the inverse coordinate itself. Only its finite difference is bounded. -/
theorem bounded_product_lipschitz {f g : E d → ℝ} {A B C D : ℝ≥0}
    (hf : LipschitzWith A f) (hg : LipschitzWith B g)
    (hC : ∀ x, |f x|≤(C : ℝ)) (hD : ∀ x, |g x|≤(D : ℝ)) :
    LipschitzWith (C*B+D*A) (fun x => f x*g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hfx : |f x-f y|≤(A : ℝ)*dist x y := by
    simpa only [Real.dist_eq] using hf.dist_le_mul x y
  have hgx : |g x-g y|≤(B : ℝ)*dist x y := by
    simpa only [Real.dist_eq] using hg.dist_le_mul x y
  rw [Real.dist_eq]
  calc
    |f x*g x-f y*g y| = |f x*(g x-g y)+g y*(f x-f y)| := by
      congr 1
      ring
    _ ≤ |f x| *|g x-g y|+|g y| *|f x-f y| := by
      simpa only [abs_mul] using abs_add_le (f x*(g x-g y)) (g y*(f x-f y))
    _ ≤ (C : ℝ)*((B : ℝ)*dist x y)+(D : ℝ)*((A : ℝ)*dist x y) :=
      add_le_add (mul_le_mul (hC x) hgx (abs_nonneg _) C.coe_nonneg)
        (mul_le_mul (hD y) hfx (abs_nonneg _) D.coe_nonneg)
    _ = ((C*B+D*A : ℝ≥0) : ℝ)*dist x y := by
      simp only [NNReal.coe_add,NNReal.coe_mul]
      ring

theorem cutoffDifference_lipschitz {χ g : E d → ℝ} {K L : ℝ≥0}
    (hχ : LipschitzWith K χ) (hg : LipschitzWith L g)
    (hcap : ∀ x, |χ x|≤1) (t : E d) :
    LipschitzWith ((L+L)+(L*‖t‖₊)*(K+K)) (cutoffDifference χ g t) := by
  have hχsq : LipschitzWith (K+K) (fun x => (χ x)^2) := by
    simpa only [one_mul,pow_two] using
      bounded_product_lipschitz (C := 1) (D := 1) hχ hχ hcap hcap
  have hχsqcap (x : E d) : |(χ x)^2|≤(1 : ℝ≥0) := by
    rw [abs_pow]
    rw [NNReal.coe_one]
    nlinarith [abs_nonneg (χ x),hcap x]
  simpa only [one_mul,cutoffDifference] using!
    bounded_product_lipschitz (C := 1) (D := L*‖t‖₊) hχsq
      (forwardDifference_lipschitz hg t) hχsqcap
      (fun x => forwardDifference_bound hg t x)

theorem cutoffDifference_bound {χ g : E d → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hcap : ∀ x, |χ x|≤1) (t x : E d) :
    |cutoffDifference χ g t x|≤(L : ℝ)*‖t‖ := by
  have hχsq : |(χ x)^2|≤1 := by
    rw [abs_pow]
    nlinarith [abs_nonneg (χ x),hcap x]
  rw [cutoffDifference,abs_mul]
  exact (mul_le_mul_of_nonneg_right hχsq (abs_nonneg _)).trans
    (by simpa only [one_mul] using forwardDifference_bound hg t x)

theorem cutoffDifference_support (χ g : E d → ℝ) (t : E d) :
    tsupport (cutoffDifference χ g t) ⊆ tsupport χ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply subset_tsupport χ
  intro hz
  exact hx (by simp only [cutoffDifference,hz,zero_pow (by decide : 2≠0),zero_mul])

theorem cutoffDifference_compact {χ : E d → ℝ} (hs : HasCompactSupport χ)
    (g : E d → ℝ) (t : E d) : HasCompactSupport (cutoffDifference χ g t) :=
  hs.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (cutoffDifference_support χ g t)

theorem backwardDifference_lipschitz {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (t : E d) :
    LipschitzWith (C+C) (backwardDifference f t) := by
  simpa only [backwardDifference,sub_eq_add_neg] using!
    (translated_lipschitz hf (-t)).sub hf

theorem backwardDifference_support {f : E d → ℝ}
    (hs : HasCompactSupport f) (t : E d) :
    tsupport (backwardDifference f t) ⊆
      ((fun x => x+t) '' tsupport f) ∪ tsupport f := by
  apply closure_minimal _
    ((hs.isCompact.image (continuous_id.add continuous_const)).isClosed.union
      (isClosed_tsupport _))
  intro x hx
  by_cases hleft : f (x-t)=0
  · right
    apply subset_tsupport f
    intro hright
    exact hx (by simp only [backwardDifference,hleft,hright,sub_self])
  · exact Or.inl ⟨x-t,subset_tsupport f hleft,sub_add_cancel x t⟩

theorem backwardDifference_compact {f : E d → ℝ}
    (hs : HasCompactSupport f) (t : E d) :
    HasCompactSupport (backwardDifference f t) :=
  ((hs.isCompact.image (continuous_id.add continuous_const)).union hs.isCompact).of_isClosed_subset (isClosed_tsupport _) (backwardDifference_support hs t)

theorem backwardDifference_support_ball {f : E d → ℝ}
    (hs : HasCompactSupport f) {c t : E d} {R r : ℝ}
    (hfs : tsupport f⊆ball c R) (ht : ‖t‖≤r) (hr : 0≤r) :
    tsupport (backwardDifference f t)⊆ball c (R+r) := by
  intro x hx
  rcases backwardDifference_support hs t hx with hx | hx
  · rcases hx with ⟨y,hy,rfl⟩
    have hyR := hfs hy
    rw [mem_ball] at hyR ⊢
    have he : dist (y+t) y=‖t‖ := by
      rw [dist_eq_norm,add_sub_cancel_left]
    have htri := dist_triangle (y+t) y c
    rw [he] at htri
    linarith
  · exact (ball_subset_ball (by linarith : R≤R+r)) (hfs hx)

theorem localizedDifference_bound {χ g : E d → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hcap : ∀ x, |χ x|≤1) (t x : E d) :
    |localizedDifference χ g t x|≤2*(L : ℝ)*‖t‖ := by
  unfold localizedDifference backwardDifference
  exact (abs_sub _ _).trans (by
    have h₁ := cutoffDifference_bound hg hcap t (x-t)
    have h₂ := cutoffDifference_bound hg hcap t x
    linarith)

theorem localizedDifference_lipschitz {χ g : E d → ℝ} {K L : ℝ≥0}
    (hχ : LipschitzWith K χ) (hg : LipschitzWith L g)
    (hcap : ∀ x, |χ x|≤1) (t : E d) :
    LipschitzWith
      (((L+L)+(L*‖t‖₊)*(K+K))+((L+L)+(L*‖t‖₊)*(K+K)))
      (localizedDifference χ g t) :=
  backwardDifference_lipschitz (cutoffDifference_lipschitz hχ hg hcap t) t

theorem localizedDifference_compact {χ : E d → ℝ} (hs : HasCompactSupport χ)
    (g : E d → ℝ) (t : E d) : HasCompactSupport (localizedDifference χ g t) :=
  backwardDifference_compact (cutoffDifference_compact hs g t) t

end RitzPk.Completion.Geometry.Host
