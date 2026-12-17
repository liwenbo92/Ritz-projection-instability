import RitzPk.Completion.Public.RegularSecondBounds
import RitzPk.Completion.Public.RegularProjectionRate

/-!
# Uniform first derivative oscillation under affine weights

The first derivatives of the residual are small on the scale of the
individual raw child. This compensates for the reciprocal diameter in
the derivative of the barycentric coefficient, including on graded meshes.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical
open RitzMain.Analysis.Sobolev Set Metric
open PolynomialHistory
open scoped Classical NNReal

variable {d : ℕ} {S T : Set (E d)} {f g : E d → E d} {α H B K : ℝ}

structure Osc (S : Set (E d)) (α H : ℝ) (f : E d → E d) : Prop where
  reg : ∀ x ∈ S, ContDiffAt ℝ 1 f x
  bound : ∀ x ∈ S, ∀ y ∈ S,
    ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ H * dist x y ^ α

namespace Osc

theorem diff (hf : Osc S α H f) {x : E d} (hx : x ∈ S) : DifferentiableAt ℝ f x :=
  (hf.reg x hx).differentiableAt one_ne_zero

theorem enlarge (hf : Osc S α H f) (hb : H ≤ B) : Osc S α B f :=
  ⟨hf.reg, fun x hx y hy => (hf.bound x hx y hy).trans
    (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg dist_nonneg _))⟩

theorem affine_deriv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (A : E d →ᵃ[ℝ] V) (x : E d) :
    HasFDerivAt (fun z => A z) A.linear.toContinuousLinearMap x := by
  have hd : (A : E d → V) = fun z => A.linear.toContinuousLinearMap z + A 0 := A.decomp
  change HasFDerivAt (A : E d → V) A.linear.toContinuousLinearMap x
  rw [hd]
  exact A.linear.toContinuousLinearMap.hasFDerivAt.add_const (A 0)

theorem affine (S : Set (E d)) (α : ℝ) (A : E d →ᵃ[ℝ] E d) :
    Osc S α 0 (fun x => A x) := by
  refine ⟨fun _ _ => ((FaceJet.affine_smooth A).of_le le_top).contDiffAt,?_⟩
  intro x _ y _
  rw [(affine_deriv A x).fderiv,(affine_deriv A y).fderiv,sub_self,norm_zero,zero_mul]

private theorem sub_difference {n : ℕ} (a b c d : E n →L[ℝ] E n) :
    a - b - (c - d) = a - c - (b - d) := by abel

private theorem add_difference {n : ℕ} (a b c d : E n →L[ℝ] E n) :
    a + b - (c + d) = a - c + (b - d) := by abel

theorem sub (hf : Osc S α H f) (hg : Osc S α B g) :
    Osc S α (H+B) (fun x => f x - g x) := by
  refine ⟨fun x hx => (hf.reg x hx).sub (hg.reg x hx),?_⟩
  intro x hx y hy
  erw [((hf.diff hx).hasFDerivAt.sub (hg.diff hx).hasFDerivAt).fderiv,
    ((hf.diff hy).hasFDerivAt.sub (hg.diff hy).hasFDerivAt).fderiv,
    sub_difference,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf.bound x hx y hy) (hg.bound x hx y hy))

theorem sum {ι : Type} (s : Finset ι) (u : ι → E d → E d)
    (hu : ∀ j ∈ s, Osc S α H (u j)) :
    Osc S α (s.card * H) (fun x => ∑ j ∈ s, u j x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty,Nat.cast_zero,zero_mul]
    exact ⟨fun _ _ => contDiffAt_const,fun x _ y _ => by simp⟩
  | @insert j s hjs ih =>
    have hj := hu j (Finset.mem_insert_self _ _)
    have hs := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
    simp only [Finset.sum_insert hjs,Finset.card_insert_of_notMem hjs,Nat.cast_add,Nat.cast_one]
    refine ⟨fun x hx => (hj.reg x hx).add (hs.reg x hx),?_⟩
    intro x hx y hy
    erw [((hj.diff hx).hasFDerivAt.add (hs.diff hx).hasFDerivAt).fderiv,
      ((hj.diff hy).hasFDerivAt.add (hs.diff hy).hasFDerivAt).fderiv,
      add_difference]
    exact (norm_add_le _ _).trans ((add_le_add (hj.bound x hx y hy)
      (hs.bound x hx y hy)).trans_eq (by ring))

/-- Pullback through any affine map. No rank assumption is needed. -/
theorem pull (hf : Osc S α H f) (ha : 0 ≤ α) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (A : E d →ᵃ[ℝ] E d) (hm : MapsTo A T S)
    (hA : ∀ x y, dist (A x) (A y) ≤ K * dist x y) :
    Osc T α (H * K^α * K) (fun x => f (A x)) := by
  let D := A.linear.toContinuousLinearMap
  have hd : ‖D‖ ≤ K := by
    have hb : LipschitzOnWith ⟨K,hK⟩ A univ :=
      LipschitzOnWith.of_dist_le_mul (fun x _ y _ => hA x y)
    exact (affine_deriv A 0).le_of_lipschitzOn Filter.univ_mem hb
  refine ⟨fun x hx => (hf.reg _ (hm hx)).comp x
    ((FaceJet.affine_smooth A).of_le le_top).contDiffAt,?_⟩
  intro x hx y hy
  have he (z : E d) (hz : z ∈ T) :
      fderiv ℝ (fun u => f (A u)) z = (fderiv ℝ f (A z)).comp D :=
    ((hf.diff (hm hz)).hasFDerivAt.comp z (affine_deriv A z)).fderiv
  have hsub (U V : E d →L[ℝ] E d) : U.comp D - V.comp D = (U-V).comp D := by
    apply ContinuousLinearMap.ext
    intro z
    rfl
  rw [he x hx,he y hy,hsub]
  have hdiff := (hf.bound _ (hm hx) _ (hm hy)).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg (hA x y) ha) hH)
  rw [Real.mul_rpow hK dist_nonneg] at hdiff
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul hdiff hd (norm_nonneg _) ((norm_nonneg _).trans hdiff)).trans_eq (by ring))

theorem cross {δ t : ℝ} (ha : 0 < α) (ha' : α ≤ 1)
    (ht : 0 ≤ t) (h : t ≤ δ) : δ^α*t ≤ δ*t^α := by
  rcases ht.eq_or_lt with he | ht'
  · subst t
    simp [Real.zero_rpow ha.ne']
  have hδ := ht'.trans_le h
  have hp := Real.rpow_le_rpow ht h (sub_nonneg.mpr ha')
  calc
    _ = δ^α * (t^(1-α) * t^α) := by rw [← Real.rpow_add ht',sub_add_cancel,Real.rpow_one]
    _ ≤ δ^α * (δ^(1-α) * t^α) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
    _ = _ := by rw [← mul_assoc,← Real.rpow_add hδ,show α+(1-α) = 1 by ring,Real.rpow_one]

private theorem product_difference (c : E d →ᵃ[ℝ] ℝ) {x y : E d}
    (hx : DifferentiableAt ℝ f x) (hy : DifferentiableAt ℝ f y) :
    ‖fderiv ℝ (fun z => c z • f z) x - fderiv ℝ (fun z => c z • f z) y‖ ≤
      ‖c x‖ * ‖fderiv ℝ f x - fderiv ℝ f y‖ +
      ‖c.linear.toContinuousLinearMap‖ * dist x y * ‖fderiv ℝ f y‖ +
      ‖c.linear.toContinuousLinearMap‖ * dist (f x) (f y) := by
  let D := c.linear.toContinuousLinearMap
  have he (z : E d) (hz : DifferentiableAt ℝ f z) :
      fderiv ℝ (fun u => c u • f u) z = c z • fderiv ℝ f z + D.smulRight (f z) := by
    erw [((affine_deriv c z).smul hz.hasFDerivAt).fderiv] <;> exact add_comm _ _
  have hd : ‖c x - c y‖ ≤ ‖D‖ * dist x y := by
    have hr : D (x-y) = c x - c y := c.linearMap_vsub x y
    rw [← hr,dist_eq_norm]
    exact D.le_opNorm _
  have hv : D.smulRight (f x) - D.smulRight (f y) = D.smulRight (f x - f y) := by
    apply ContinuousLinearMap.ext
    intro z
    change D z • f x - D z • f y = D z • (f x - f y)
    exact (smul_sub _ _ _).symm
  have hw : c x • fderiv ℝ f x - c y • fderiv ℝ f y =
      c x • (fderiv ℝ f x - fderiv ℝ f y) + (c x - c y) • fderiv ℝ f y := by
    rw [smul_sub]
    have hs := sub_smul (c x) (c y) (fderiv ℝ f y)
    refine Eq.trans ?_ (congrArg (fun z => c x • fderiv ℝ f x - c x • fderiv ℝ f y + z) hs.symm)
    abel
  rw [he x hx,he y hy,add_difference,hv,hw]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans ?_) ?_
  · rw [norm_smul,norm_smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  · rw [ContinuousLinearMap.norm_smulRight_apply,dist_eq_norm] <;> exact le_rfl

/-- Both product-rule terms cost one local diameter. The common small
bound concerns the composite residual on the raw reference cell. -/
theorem weighted {L : ℝ} (hf : Osc S α H f) (ha : 0 < α) (ha' : α ≤ 1)
    (hL : 0 ≤ L)
    (hs : S ⊆ closure (interior S)) (hb : Bornology.IsBounded S)
    (hl : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ L * diam S ^ α * dist x y)
    (c : E d →ᵃ[ℝ] ℝ) (hc : ∀ x ∈ S, ‖c x‖ ≤ 1)
    (hD : ‖c.linear.toContinuousLinearMap‖ * diam S ≤ K) :
    Osc S α (H + 2*K*L) (fun z => c z • f z) := by
  refine ⟨fun x hx => (((FaceJet.affine_smooth c).of_le
    (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)).contDiffAt).smul (hf.reg x hx),?_⟩
  intro x hx y hy
  let D := ‖c.linear.toContinuousLinearMap‖
  have hd : 0 ≤ D := norm_nonneg _
  have hy' := derivative_closed hs hf.reg
    (mul_nonneg hL (Real.rpow_nonneg diam_nonneg α)) hl hy
  have ht := cross ha ha' (show 0 ≤ dist x y from dist_nonneg) (dist_le_diam_of_mem hb hx hy)
  have hcross : D * (L * diam S ^ α * dist x y) ≤ K * L * dist x y ^ α := by
    calc
      _ = D * L * (diam S ^ α * dist x y) := by ring
      _ ≤ D * L * (diam S * dist x y ^ α) :=
        mul_le_mul_of_nonneg_left ht (mul_nonneg hd hL)
      _ = (D * diam S) * L * dist x y ^ α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hL)
        (Real.rpow_nonneg dist_nonneg _)
  apply (product_difference c (hf.diff hx) (hf.diff hy)).trans
  have hu := mul_le_mul (hc x hx) (hf.bound x hx y hy) (norm_nonneg _) zero_le_one
  have hv : D * dist x y * ‖fderiv ℝ f y‖ ≤ K * L * dist x y ^ α := by
    refine (mul_le_mul_of_nonneg_left hy' (mul_nonneg hd dist_nonneg)).trans ?_
    exact (show D * dist x y * (L * diam S ^ α) =
      D * (L * diam S ^ α * dist x y) by ring).le.trans hcross
  have hw := (mul_le_mul_of_nonneg_left (hl x hx y hy) hd).trans hcross
  exact (add_le_add (add_le_add hu hv) hw).trans_eq (by ring)

/-- Equality on a full-dimensional closed cell transfers the ambient
derivatives of two C¹ representatives. -/
theorem transfer (hf : Osc S α H f) (hs : S ⊆ closure (interior S))
    (hg : ∀ x ∈ S, ContDiffAt ℝ 1 g x) (he : EqOn g f S) : Osc S α H g := by
  have hd (z : E d) (hz : z ∈ S) : fderiv ℝ g z = fderiv ℝ f z := by
    have hc : ‖fderiv ℝ (fun x => g x - f x) z‖ ≤ 0 := by
      refine derivative_closed hs (fun x hx => (hg x hx).sub (hf.reg x hx)) le_rfl ?_ hz
      intro x hx y hy
      simp only [he hx,he hy,sub_self,dist_self,zero_mul,le_refl]
    erw [(((hg z hz).differentiableAt one_ne_zero).hasFDerivAt.sub
      (hf.diff hz).hasFDerivAt).fderiv] at hc
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hc (norm_nonneg _)))
  refine ⟨hg,?_⟩
  intro x hx y hy
  rw [hd x hx,hd y hy]
  exact hf.bound x hx y hy

end Osc
end RitzPk.Completion.Public.RegularPhysical
