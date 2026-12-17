import RitzPk.Completion.Public.RegularFilteredBounds

/-!
# Two-point estimates in raw coordinates

The derivative of an affine weight is constant. Each differentiation
either passes to the companion or produces a constant linear image
of its lower derivative. The lower difference is estimated on a
convex cell, never on its physical curved image.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal
open PolynomialHistory.NodalImage
open scoped Classical BigOperators NNReal Topology

variable {d n q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {f g : E d → V} {x y : E d}

theorem jet_add_eq (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    iteratedFDeriv ℝ n (fun z => f z + g z) x =
      iteratedFDeriv ℝ n f x + iteratedFDeriv ℝ n g x := by
  induction n generalizing V with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,map_add]
  | succ n ih =>
    have he : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 x]
        fun z => fderiv ℝ f z + fderiv ℝ g z := by
      filter_upwards [HigherHolder.diff hf,HigherHolder.diff hg] with z hz hz'
      exact (hz.hasFDerivAt.add hz'.hasFDerivAt).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he n).self_of_nhds,
      ih (HigherHolder.derivative hf) (HigherHolder.derivative hg),map_add]

theorem jet_sub_eq (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    iteratedFDeriv ℝ n (fun z => f z - g z) x =
      iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n g x := by
  induction n generalizing V with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,map_sub]
  | succ n ih =>
    have he : fderiv ℝ (fun z => f z - g z) =ᶠ[𝓝 x]
        fun z => fderiv ℝ f z - fderiv ℝ g z := by
      filter_upwards [HigherHolder.diff hf,HigherHolder.diff hg] with z hz hz'
      exact (hz.hasFDerivAt.sub hz'.hasFDerivAt).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he n).self_of_nhds,
      ih (HigherHolder.derivative hf) (HigherHolder.derivative hg)]
    exact (continuousMultilinearCurryRightEquiv' ℝ n (E d) V).symm.toLinearEquiv.map_sub _ _

omit [FiniteDimensional ℝ V] in
private theorem jet_delta_succ (f : E d → V) (x y : E d) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) f x - iteratedFDeriv ℝ (n+1) f y‖ =
      ‖iteratedFDeriv ℝ n (fderiv ℝ f) x - iteratedFDeriv ℝ n (fderiv ℝ f) y‖ := by
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, ← dist_eq_norm]
  exact (continuousMultilinearCurryRightEquiv' ℝ n (E d) V).symm.isometry.dist_eq _ _

theorem jet_linear_delta (A : E d →ᵃ[ℝ] E d) (T : V →L[ℝ] W)
    {B K : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K) (hT : ∀ v, ‖T v‖ ≤ B * ‖v‖)
    (hA : ‖A.linear.toContinuousLinearMap‖ ≤ K)
    (hf : ContDiffAt ℝ n f (A x)) (hg : ContDiffAt ℝ n f (A y)) :
    ‖iteratedFDeriv ℝ n (fun z => T (f (A z))) x -
      iteratedFDeriv ℝ n (fun z => T (f (A z))) y‖ ≤
      B * K^n * ‖iteratedFDeriv ℝ n f (A x) - iteratedFDeriv ℝ n f (A y)‖ := by
  induction n generalizing V W B with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,
      LinearIsometryEquiv.norm_map,pow_zero,mul_one]
    exact hT _
  | succ n ih =>
    let D := A.linear.toContinuousLinearMap
    let L : (E d →L[ℝ] V) →ₗ[ℝ] (E d →L[ℝ] W) := {
      toFun := fun M => T.comp (M.comp D)
      map_add' := by
        intro M N
        apply ContinuousLinearMap.ext
        intro v
        exact map_add T (M (D v)) (N (D v))
      map_smul' := by
        intro a M
        apply ContinuousLinearMap.ext
        intro v
        exact map_smul T a (M (D v)) }
    have hL (M : E d →L[ℝ] V) : ‖L.toContinuousLinearMap M‖ ≤ B*K*‖M‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      apply (hT (M (D v))).trans
      have hD := (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left ((M.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hD (norm_nonneg _))) hb).trans_eq (by ring)
    have he (p : E d) (hp : ContDiffAt ℝ (↑(n+1 : ℕ)) f (A p)) :
        fderiv ℝ (fun z => T (f (A z))) =ᶠ[𝓝 p]
          fun z => L.toContinuousLinearMap (fderiv ℝ f (A z)) := by
      have ha := (RegularPhysical.Osc.affine_deriv A p).continuousAt
      filter_upwards [ha.eventually (HigherHolder.diff hp)] with z hz
      exact (T.hasFDerivAt.comp z
        (hz.hasFDerivAt.comp z (RegularPhysical.Osc.affine_deriv A z))).fderiv
    simp only [jet_delta_succ]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (he x hf) n).self_of_nhds,
      (Filter.EventuallyEq.iteratedFDeriv ℝ (he y hg) n).self_of_nhds]
    have h := ih L.toContinuousLinearMap (mul_nonneg hb hk) hL (HigherHolder.derivative hf)
      (HigherHolder.derivative hg)
    exact h.trans_eq (by rw [pow_succ]; ring)

variable {S : Set (E d)} {H B K α : ℝ}

/-- The constant is prescribed before the domain and map are chosen. -/
structure Variation (n : ℕ) (S : Set (E d)) (α H : ℝ) (f : E d → V) : Prop where
  reg : ∀ x ∈ S, ContDiffAt ℝ n f x
  bound : ∀ x ∈ S, ∀ y ∈ S,
    ‖iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n f y‖ ≤ H * dist x y ^ α

namespace Variation
theorem enlarge (hf : Variation n S α H f) (hb : H ≤ B) : Variation n S α B f :=
  ⟨hf.reg,fun x hx y hy => (hf.bound x hx y hy).trans
    (mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg dist_nonneg _))⟩

theorem sub (hf : Variation n S α H f) (hg : Variation n S α B g) :
    Variation n S α (H+B) (fun x => f x - g x) := by
  refine ⟨fun x hx => (hf.reg x hx).sub (hg.reg x hx),?_⟩
  intro x hx y hy
  rw [jet_sub_eq (hf.reg x hx) (hg.reg x hx),jet_sub_eq (hf.reg y hy) (hg.reg y hy),
    sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf.bound x hx y hy) (hg.bound x hx y hy))

theorem add (hf : Variation n S α H f) (hg : Variation n S α B g) :
    Variation n S α (H+B) (fun x => f x + g x) := by
  refine ⟨fun x hx => (hf.reg x hx).add (hg.reg x hx),?_⟩
  intro x hx y hy
  rw [jet_add_eq (hf.reg x hx) (hg.reg x hx),jet_add_eq (hf.reg y hy) (hg.reg y hy),
    add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.bound x hx y hy) (hg.bound x hx y hy))

theorem polynomial {p : E d → E d} (hp : VectorPolynomial n p) :
    Variation n S α 0 p := by
  refine ⟨fun _ _ => (hp.smooth.of_le le_top).contDiffAt,?_⟩
  intro x _ y _
  rw [hp.top_constant x y,sub_self,norm_zero,zero_mul]

theorem sum {ι : Type} (s : Finset ι) (u : ι → E d → E d)
    (hu : ∀ j ∈ s, Variation n S α H (u j)) :
    Variation n S α (s.card * H) (fun x => ∑ j ∈ s, u j x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul]
    exact polynomial (p := (0 : E d → E d)) (zero_degree n)
  | @insert j s hjs ih =>
    have hj := hu j (Finset.mem_insert_self _ _)
    have hs := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
    simp only [Finset.sum_insert hjs,Finset.card_insert_of_notMem hjs,Nat.cast_add,Nat.cast_one]
    exact (hj.add hs).enlarge (by apply le_of_eq; ring)

theorem pull {T : Set (E d)} (hf : Variation n S α H f) (A : E d →ᵃ[ℝ] E d)
    (h : MapsTo A T S) (ha : 0 ≤ α) (hh : 0 ≤ H) (hk : 0 ≤ K)
    (hA : ∀ x y, dist (A x) (A y) ≤ K*dist x y) :
    Variation n T α (K^n * (H*K^α)) (fun x => f (A x)) := by
  refine ⟨fun x hx => (hf.reg _ (h hx)).comp x
    ((PolynomialHistory.FaceJet.affine_smooth A).of_le le_top).contDiffAt,?_⟩
  intro x hx y hy
  have hl : LipschitzOnWith ⟨K,hk⟩ A univ :=
    LipschitzOnWith.of_dist_le_mul (fun x _ y _ => hA x y)
  have hd : ‖A.linear.toContinuousLinearMap‖ ≤ K :=
    (RegularPhysical.Osc.affine_deriv A 0).le_of_lipschitzOn univ_mem hl
  have hm := jet_linear_delta (x := x) (y := y) (f := f) A (ContinuousLinearMap.id ℝ V) zero_le_one hk
    (fun t => by rw [one_mul] <;> exact le_rfl) hd (hf.reg _ (h hx)) (hf.reg _ (h hy))
  rw [one_mul] at hm
  have ht := (hf.bound _ (h hx) _ (h hy)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hA x y) ha) hh)
  rw [Real.mul_rpow hk dist_nonneg] at ht
  exact hm.trans ((mul_le_mul_of_nonneg_left ht (pow_nonneg hk n)).trans_eq (by ring))

theorem derivative (hf : Variation (n+1) S α H f) : Variation n S α H (fderiv ℝ f) := by
  refine ⟨fun x hx => HigherHolder.derivative (hf.reg x hx),?_⟩
  intro x hx y hy
  simpa only [jet_delta_succ] using hf.bound x hx y hy

set_option maxHeartbeats 1800000 in
theorem weight (hf : Variation n S α H f) (ha : 0 < α) (ha' : α ≤ 1)
    (hb : 0 ≤ B) (hk : 0 ≤ K) (hs : Convex ℝ S) (hs' : Bornology.IsBounded S)
    (ht : ∀ z ∈ S, ‖iteratedFDeriv ℝ n f z‖ ≤ B * diam S ^ α)
    (c : E d →ᵃ[ℝ] ℝ) (hc : ∀ x ∈ S, ‖c x‖ ≤ 1)
    (hD : ‖c.linear.toContinuousLinearMap‖ * diam S ≤ K) :
    Variation n S α (H + ((n:ℝ)+1)*K*B) (fun z => c z • f z) := by
  have cross (x : E d) (hx : x ∈ S) (y : E d) (hy : y ∈ S) :
      ‖c.linear.toContinuousLinearMap‖ * (B * diam S ^ α * dist x y) ≤ K * B * dist x y ^ α := by
    let D := ‖c.linear.toContinuousLinearMap‖
    have h := RegularPhysical.Osc.cross ha ha' (show 0 ≤ dist x y from dist_nonneg)
      (dist_le_diam_of_mem hs' hx hy)
    calc
      _ = D * B * (diam S ^ α * dist x y) := by ring
      _ ≤ D * B * (diam S * dist x y ^ α) :=
        mul_le_mul_of_nonneg_left h (mul_nonneg (norm_nonneg _) hb)
      _ = (D * diam S) * B * dist x y ^ α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hD hb)
        (Real.rpow_nonneg dist_nonneg _)
  have reg (z : E d) (hz : z ∈ S) : ContDiffAt ℝ n (fun y => c y • f y) z :=
    (((PolynomialHistory.FaceJet.affine_smooth c).of_le le_top).contDiffAt).smul (hf.reg z hz)
  clear hk
  induction n generalizing V with
  | zero =>
    refine ⟨reg,?_⟩
    intro x hx y hy
    have hm := hf.bound x hx y hy
    have hv := ht y hy
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,
      LinearIsometryEquiv.norm_map] at hm hv ⊢
    have hd : ‖c x - c y‖ ≤ ‖c.linear.toContinuousLinearMap‖ * dist x y := by
      have hr : c.linear.toContinuousLinearMap (x-y) = c x - c y := c.linearMap_vsub x y
      rw [← hr,dist_eq_norm]
      exact c.linear.toContinuousLinearMap.le_opNorm _
    rw [show c x • f x - c y • f y =
        c x • (f x - f y) + (c x - c y) • f y by rw [smul_sub,sub_smul]; abel]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul]
    have h₁ := (mul_le_of_le_one_left (norm_nonneg _) (hc x hx)).trans hm
    have h₂ := mul_le_mul hd hv (norm_nonneg _) (mul_nonneg (norm_nonneg _) dist_nonneg)
    have h₃ := h₂.trans ((show ‖c.linear.toContinuousLinearMap‖ * dist x y *
        (B * diam S ^ α) = ‖c.linear.toContinuousLinearMap‖ * (B * diam S ^ α * dist x y)
      by ring).le.trans (cross x hx y hy))
    exact (add_le_add h₁ h₃).trans_eq (by push_cast; ring)
  | succ n ih =>
    let D := c.linear.toContinuousLinearMap
    let L : V →ₗ[ℝ] (E d →L[ℝ] V) := {
      toFun := fun v => D.smulRight v
      map_add' := by
        intro v w
        apply ContinuousLinearMap.ext
        intro z
        exact smul_add (D z) v w
      map_smul' := by
        intro a v
        apply ContinuousLinearMap.ext
        intro z
        exact smul_comm (D z) a v }
    let T := L.toContinuousLinearMap
    have hT (v : V) : ‖T v‖ ≤ ‖D‖ * ‖v‖ := by
      change ‖D.smulRight v‖ ≤ _
      rw [ContinuousLinearMap.norm_smulRight_apply] <;> exact le_rfl
    have he (z : E d) (hz : z ∈ S) : fderiv ℝ (fun y => c y • f y) =ᶠ[𝓝 z]
        fun y => c y • fderiv ℝ f y + T (f y) := by
      filter_upwards [HigherHolder.diff (hf.reg z hz)] with w hw
      erw [((RegularPhysical.Osc.affine_deriv c w).smul hw.hasFDerivAt).fderiv] <;>
        first | rfl | exact add_comm (D.smulRight (f w)) (c w • fderiv ℝ f w)
    have hI : ‖(AffineMap.id ℝ (E d)).linear.toContinuousLinearMap‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      rw [one_mul] <;> exact le_rfl
    have hf' (z : E d) (hz : z ∈ S) : ContDiffAt ℝ n f z :=
      (hf.reg z hz).of_le (by exact_mod_cast Nat.le_succ n)
    have hpost : Variation n S α (K*B) (fun z => T (f z)) := by
      refine ⟨fun z hz => T.contDiff.contDiffAt.comp z (hf' z hz),?_⟩
      intro x hx y hy
      have h := jet_linear_delta (x := x) (y := y) (f := f) (AffineMap.id ℝ (E d)) T
        (norm_nonneg D) zero_le_one hT hI (hf' x hx) (hf' y hy)
      simp only [AffineMap.id_apply,one_pow,mul_one] at h
      exact h.trans ((mul_le_mul_of_nonneg_left (last_lip hs hf.reg ht x hx y hy)
        (norm_nonneg D)).trans (cross x hx y hy))
    have ht' (z : E d) (hz : z ∈ S) :
        ‖iteratedFDeriv ℝ n (fderiv ℝ f) z‖ ≤ B * diam S ^ α := by
      simpa only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
        LinearIsometryEquiv.norm_map] using ht z hz
    have hw := ih hf.derivative ht' (fun z hz =>
      (((PolynomialHistory.FaceJet.affine_smooth c).of_le le_top).contDiffAt).smul
        (hf.derivative.reg z hz))
    refine ⟨reg,?_⟩
    intro x hx y hy
    simp only [jet_delta_succ]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (he x hx) n).self_of_nhds,
      (Filter.EventuallyEq.iteratedFDeriv ℝ (he y hy) n).self_of_nhds]
    exact ((hw.add hpost).bound x hx y hy).trans_eq (by push_cast; ring)

end Variation
end RitzPk.Completion.Public.FilteredLift
