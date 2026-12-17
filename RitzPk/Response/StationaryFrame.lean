import RitzPk.Response.OrderedTree

/-! H §3.2 / P31–P35: response on the entire gauge-fixed frame and
complete trace quotient. The finite physical frame, constant gauge and
complete zero-child section must be produced by the seed construction.
No indefinite terminal form is admitted. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators

variable {H X ι : Type*} [AddCommGroup H] [Module ℝ H]
  [FiniteDimensional ℝ H] [AddCommGroup X] [Module ℝ X] [Fintype ι]

def actionLE (a b : RealAction X) : Prop := ∀ x, a x x ≤ b x x

theorem actionPositive_psd (a : RealAction X) (h : actionPositive a) : actionPSD a := by
  intro x
  by_cases hx : x = 0
  · simp [hx]
  · exact (h x hx).le

theorem actionPSD_smul (a : RealAction X) (ha : actionPSD a) (r : ℝ) (hr : 0 ≤ r) :
    actionPSD (r • a) := by
  intro x
  simpa [LinearMap.smul_apply,smul_eq_mul] using mul_nonneg hr (ha x)

theorem actionSymmetric_smul (a : RealAction X) (ha : actionSymmetric a) (r : ℝ) :
    actionSymmetric (r • a) := by
  intro x y
  simp [LinearMap.smul_apply,ha x y]

/-- Gauge-fixed fields: only the common constant is removed; H is not
an arbitrary reduced span. The physical interpretation of H and X is a
separate gate. `zeroChild` refers to every child quotient coordinate. -/
structure ResponseFrame (H X ι : Type*) [AddCommGroup H] [Module ℝ H]
    [AddCommGroup X] [Module ℝ X] [Fintype ι] where
  bare : RealAction H
  bareSymm : actionSymmetric bare
  barePos : actionPositive bare
  root : H →ₗ[ℝ] X
  child : ι → H →ₗ[ℝ] X
  weight : ι → ℝ
  weightNonneg : ∀ i, 0 ≤ weight i
  zeroChild : X →ₗ[ℝ] H
  rootSection : ∀ x, root (zeroChild x) = x
  childZero : ∀ i x, child i (zeroChild x) = 0

namespace ResponseFrame
variable (F : ResponseFrame H X ι)

def childAction (A : RealAction X) : RealAction H :=
  ∑ i, F.weight i • pullAction A (F.child i)

def loaded (A : RealAction X) : RealAction H := F.bare + F.childAction A

@[simp] theorem loaded_apply (A : RealAction X) (u v : H) :
    F.loaded A u v = F.bare u v + ∑ i, F.weight i * A (F.child i u) (F.child i v) := by
  simp [loaded,childAction,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem loaded_symm (A : RealAction X) (hA : actionSymmetric A) : actionSymmetric (F.loaded A) := by
  intro u v
  rw [F.loaded_apply, F.loaded_apply, F.bareSymm u v]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hA (F.child i u) (F.child i v)]

theorem loaded_ge_bare (A : RealAction X) (hA : actionPSD A) (u : H) :
    F.bare u u ≤ F.loaded A u u := by
  rw [F.loaded_apply]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (F.weightNonneg i) (hA _))

theorem loaded_positive (A : RealAction X) (hA : actionPSD A) : actionPositive (F.loaded A) :=
  fun u hu => (F.barePos u hu).trans_le (F.loaded_ge_bare A hA u)

theorem loaded_kernel_positive (A : RealAction X) (hA : actionPSD A) :
    actionPositive (kernelAction (F.loaded A) F.root) := by
  intro u hu
  exact F.loaded_positive A hA u (fun h => hu (Subtype.ext h))

def lift (A : RealAction X) (hA : actionPSD A) : X →ₗ[ℝ] H :=
  finiteFibreLift (F.loaded A) F.root F.zeroChild (F.loaded_kernel_positive A hA)

def response (A : RealAction X) (hA : actionPSD A) : RealAction X := pullAction (F.loaded A) (F.lift A hA)

theorem lift_trace (A : RealAction X) (hA : actionPSD A) (x : X) : F.root (F.lift A hA x) = x :=
  finiteFibreLift_trace _ _ _ F.rootSection _ x

theorem lift_minimizes (A : RealAction X) (hAs : actionSymmetric A) (hA : actionPSD A) (x : X) :
    minimizesFibre (F.loaded A) F.root x (F.lift A hA x) :=
  finiteFibreLift_minimizes _ (F.loaded_symm A hAs) (actionPositive_psd _ (F.loaded_positive A hA))
    _ _ F.rootSection _ x

theorem response_psd (A : RealAction X) (hA : actionPSD A) : actionPSD (F.response A hA) :=
  pullAction_psd _ (actionPositive_psd _ (F.loaded_positive A hA)) _

theorem response_symm (A : RealAction X) (hAs : actionSymmetric A) (hA : actionPSD A) :
    actionSymmetric (F.response A hA) := pullAction_symm _ (F.loaded_symm A hAs) _

theorem response_positive (A : RealAction X) (hA : actionPSD A) : actionPositive (F.response A hA) := by
  intro x hx
  apply F.loaded_positive A hA
  intro h
  apply hx
  rw [← F.lift_trace A hA x,h,map_zero]

def zeroPSD : actionPSD (0 : RealAction X) := by intro x; simp

def zeroSymm : actionSymmetric (0 : RealAction X) := by intro x y; simp

def lower : RealAction X := F.response 0 zeroPSD

def upper : RealAction X := pullAction F.bare F.zeroChild

theorem loaded_mono {A B : RealAction X} (hAB : actionLE A B) : actionLE (F.loaded A) (F.loaded B) := by
  intro u
  simp only [F.loaded_apply]
  exact add_le_add_right (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hAB (F.child i u)) (F.weightNonneg i)) _

theorem response_mono {A B : RealAction X} (hAs : actionSymmetric A) (hBs : actionSymmetric B)
    (hA : actionPSD A) (hB : actionPSD B) (hAB : actionLE A B) :
    actionLE (F.response A hA) (F.response B hB) := by
  intro x
  exact response_mono_of_minimizers _ _ F.root (F.loaded_mono hAB) x _ _
    (F.lift_minimizes A hAs hA x) (F.lift_minimizes B hBs hB x)

theorem response_bounds (A : RealAction X) (hAs : actionSymmetric A) (hA : actionPSD A) :
    actionLE F.lower (F.response A hA) ∧ actionLE (F.response A hA) F.upper := by
  constructor
  · exact F.response_mono zeroSymm hAs zeroPSD hA (by intro x; simpa using hA x)
  · intro x
    have h := (F.lift_minimizes A hAs hA x).2 (F.zeroChild x) (F.rootSection x)
    change F.response A hA x x ≤ _ at h
    simpa [upper,F.loaded_apply,F.childZero] using h

/-- The monotone iteration has a PSD witness at every step. -/
def iterate : ℕ → {A : RealAction X // actionPSD A}
  | 0 => ⟨0,zeroPSD⟩
  | n+1 => let A := iterate n; ⟨F.response A.val A.property,F.response_psd A.val A.property⟩

theorem iterate_symm (n : ℕ) : actionSymmetric (F.iterate n).val := by
  induction n with
  | zero => exact zeroSymm
  | succ n ih => exact F.response_symm _ ih _

theorem iterate_step (n : ℕ) : actionLE (F.iterate n).val (F.iterate (n+1)).val := by
  induction n with
  | zero => intro x; simpa [iterate] using (F.iterate 1).property x
  | succ n ih => exact F.response_mono (F.iterate_symm n) (F.iterate_symm (n+1)) _ _ ih

theorem iterate_bounds (n : ℕ) : actionLE F.lower (F.iterate (n+1)).val ∧ actionLE (F.iterate (n+1)).val F.upper :=
  F.response_bounds _ (F.iterate_symm n) _

/-- Fixed point supplied only after the monotone-limit proof. This is
an intermediate theorem hypothesis, not an assumption in a public FEM endpoint. -/
structure FixedResponse where
  S : RealAction X
  symm : actionSymmetric S
  psd : actionPSD S
  fixed : F.response S psd = S

def transfer (S : F.FixedResponse) (i : ι) : Module.End ℝ X := (F.child i).comp (F.lift S.S S.psd)

theorem fixed_positive (S : F.FixedResponse) : actionPositive S.S := by
  rw [← S.fixed]
  exact F.response_positive _ _

theorem fixed_energy (S : F.FixedResponse) (x : X) :
    S.S x x = F.bare (F.lift S.S S.psd x) (F.lift S.S S.psd x) +
      ∑ i, F.weight i * S.S (F.transfer S i x) (F.transfer S i x) := by
  conv_lhs => rw [← S.fixed]
  exact F.loaded_apply _ _ _

theorem bare_floor (A : RealAction X) (hA : actionPSD A) (x : X) :
    F.lower x x ≤ F.bare (F.lift A hA x) (F.lift A hA x) := by
  have h := (F.lift_minimizes 0 zeroSymm zeroPSD x).2 _ (F.lift_trace A hA x)
  simpa [lower,response,F.loaded_apply] using h

/-- Strict leaf contraction from the *bare* floor, not from a transfer
contraction assumed separately. The finite-dimensional comparison L≥(1−θ)S
will be discharged by the positive-form comparison gate. -/
theorem fixed_child_contraction (S : F.FixedResponse) (θ : ℝ)
    (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x) (x : X) :
    (∑ i, F.weight i * S.S (F.transfer S i x) (F.transfer S i x)) ≤ θ*S.S x x := by
  have h := F.fixed_energy S x
  have hl := (hfloor x).trans (F.bare_floor S.S S.psd x)
  linarith

theorem fixed_leaf_decay (S : F.FixedResponse) (θ : ℝ) (hθ : 0 ≤ θ)
    (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x) (n : ℕ) (x : X) :
    leafMass (F.transfer S) F.weight (fun y => S.S y y) n x ≤ θ^n*S.S x x :=
  leafMass_decay _ _ _ F.weightNonneg θ hθ (F.fixed_child_contraction S θ hfloor) n x

/-- Scalar lower comparison (H 3.4). Evaluate the split objective at the
actual minimizer of the scaled form. -/
theorem fixed_response_lower (S : F.FixedResponse) (θ a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x) (x : X) :
    (1-θ*(1-a))*S.S x x ≤ F.response (a • S.S) (actionPSD_smul _ S.psd a ha) x x := by
  let u := F.lift (a • S.S) (actionPSD_smul _ S.psd a ha) x
  have h₁ := (F.lift_minimizes S.S S.symm S.psd x).2 u (F.lift_trace _ _ x)
  change F.response S.S S.psd x x ≤ _ at h₁
  rw [S.fixed] at h₁
  have h₂ := (hfloor x).trans (F.bare_floor (a • S.S) (actionPSD_smul _ S.psd a ha) x)
  have he : F.loaded (a • S.S) u u = a*F.loaded S.S u u + (1-a)*F.bare u u := by
    simp only [F.loaded_apply,LinearMap.smul_apply,smul_eq_mul]
    have hsum : (∑ i, F.weight i * (a * S.S (F.child i u) (F.child i u))) =
        ∑ i, a * (F.weight i * S.S (F.child i u) (F.child i u)) := by
      apply Finset.sum_congr rfl; intro i hi; ring
    rw [hsum, ← Finset.mul_sum]; ring
  change _ ≤ F.loaded (a • S.S) u u
  rw [he]
  have h₁' := mul_le_mul_of_nonneg_left h₁ ha
  have h₂' := mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr ha1)
  dsimp only [u] at h₁' h₂' ⊢
  linarith

/-- Scalar upper comparison (H 3.4), using the stationary field as an
actual competitor. -/
theorem fixed_response_upper (S : F.FixedResponse) (θ b : ℝ) (hb : 1 ≤ b)
    (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x) (x : X) :
    F.response (b • S.S) (actionPSD_smul _ S.psd b (by linarith)) x x ≤ (1+θ*(b-1))*S.S x x := by
  let u := F.lift S.S S.psd x
  have hm := (F.lift_minimizes (b • S.S) (actionSymmetric_smul _ S.symm b)
    (actionPSD_smul _ S.psd b (by linarith)) x).2 u (F.lift_trace _ _ x)
  have he := F.fixed_energy S x
  have ht := F.fixed_child_contraction S θ hfloor x
  have hmult := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hb)
  have hsplit : F.loaded (b • S.S) u u = S.S x x + (b-1)*
      (∑ i, F.weight i * S.S (F.transfer S i x) (F.transfer S i x)) := by
    simp only [F.loaded_apply,LinearMap.smul_apply,smul_eq_mul]
    change _ = _ + (b-1)*(∑ i, F.weight i * S.S (F.child i u) (F.child i u))
    have hsum : (∑ i, F.weight i * (b * S.S (F.child i u) (F.child i u))) =
        b * (∑ i, F.weight i * S.S (F.child i u) (F.child i u)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i hi; ring
    rw [hsum]
    change S.S x x = _ + (∑ i, F.weight i * S.S (F.child i u) (F.child i u)) at he
    linarith
  change F.response _ _ x x ≤ _ at hm
  rw [hsplit] at hm
  nlinarith
end ResponseFrame
end RitzPk
