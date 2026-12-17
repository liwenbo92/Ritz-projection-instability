import RitzPk.Interface.PatchEnergy
import RitzPk.Response.QuadraticMinimization

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators
variable {d : ℕ} {ι : Type*} [Fintype ι]

private theorem smoothGradient_add {f g : E d → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : E d) : gradient (f+g) x = gradient f x + gradient g x := by
  unfold gradient
  change (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ (f + g) x) = _
  rw [((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv,map_add]

private theorem smoothGradient_smul {f : E d → ℝ} (hf : Differentiable ℝ f) (r : ℝ) (x : E d) :
    gradient (r • f) x = r • gradient f x := by
  unfold gradient
  change (InnerProductSpace.toDual ℝ (E d)).symm (fderiv ℝ (fun y => r*f y) x) = _
  rw [((hf x).hasFDerivAt.const_mul r).fderiv,map_smul]

variable {degree : ι → ℕ} {cells : ι → Set (E d)}

theorem matchedEnergy_cell_integrable (hc : ∀ i, IsCompact (cells i))
    (p q : matchedLocalPk degree cells) (i : ι) :
    IntegrableOn (fun x => inner ℝ (gradient (p.val i).val x) (gradient (q.val i).val x)) (cells i) :=
  ((polynomialGradient_continuous (p.val i).property).inner
    (polynomialGradient_continuous (q.val i).property)).continuousOn.integrableOn_compact (hc i)

theorem matchedEnergy_add_left (hc : ∀ i, IsCompact (cells i))
    (p q w : matchedLocalPk degree cells) : matchedEnergy (p+q) w = matchedEnergy p w + matchedEnergy q w := by
  unfold matchedEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  change (∫ x in cells i, inner ℝ (gradient ((p.val i).val+(q.val i).val) x) (gradient (w.val i).val x)) = _
  have hp : Differentiable ℝ (p.val i).val := (totalDegree_contDiff (p.val i).property).differentiable (by simp)
  have hq : Differentiable ℝ (q.val i).val := (totalDegree_contDiff (q.val i).property).differentiable (by simp)
  simp_rw [smoothGradient_add hp hq,inner_add_left]
  exact integral_add (matchedEnergy_cell_integrable hc p w i) (matchedEnergy_cell_integrable hc q w i)

theorem matchedEnergy_smul_left (r : ℝ) (p q : matchedLocalPk degree cells) :
    matchedEnergy (r • p) q = r * matchedEnergy p q := by
  unfold matchedEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (∫ x in cells i, inner ℝ (gradient (r • (p.val i).val) x) (gradient (q.val i).val x)) = _
  have hp : Differentiable ℝ (p.val i).val := (totalDegree_contDiff (p.val i).property).differentiable (by simp)
  simp_rw [smoothGradient_smul hp r,real_inner_smul_left,integral_const_mul]

def matchedEnergyAction (hc : ∀ i, IsCompact (cells i)) : RealAction (matchedLocalPk degree cells) where
  toFun p :=
    { toFun := matchedEnergy p
      map_add' q w := by rw [matchedEnergy_symm p (q+w),matchedEnergy_add_left hc,matchedEnergy_symm q p,matchedEnergy_symm w p]
      map_smul' r q := by
        change matchedEnergy p (r • q) = r * matchedEnergy p q
        rw [matchedEnergy_symm p (r • q),matchedEnergy_smul_left,matchedEnergy_symm q p] }
  map_add' p q := by ext w; exact matchedEnergy_add_left hc p q w
  map_smul' r p := by ext w; exact matchedEnergy_smul_left r p w

@[simp] theorem matchedEnergyAction_apply (hc : ∀ i, IsCompact (cells i)) (p q : matchedLocalPk degree cells) :
    matchedEnergyAction hc p q = matchedEnergy p q := rfl

theorem matchedEnergyAction_symm (hc : ∀ i, IsCompact (cells i)) :
    actionSymmetric (matchedEnergyAction (degree := degree) hc) := matchedEnergy_symm

theorem matchedEnergyAction_psd (hc : ∀ i, IsCompact (cells i)) :
    actionPSD (matchedEnergyAction (degree := degree) hc) := matchedEnergy_self_nonneg

/-- Keep the module structure on the kernel induced by the given domain. -/
abbrev kernelPositive {H X : Type*} [AddCommGroup H] [Module ℝ H]
    [AddCommGroup X] [Module ℝ X] (a : RealAction H) (R : H →ₗ[ℝ] X) : Prop :=
  actionPositive (kernelAction a R)

/-- A root condition detecting the common constant has a positive kernel.
The full trace and actual incidence hypotheses must be proved for the
physical seed; they are not inferred from matrix positivity alone. -/
theorem matchedEnergy_rootKernel_positive [Nonempty ι] {X : Type*} [AddCommGroup X] [Module ℝ X]
    (hc : ∀ i, IsCompact (cells i)) (hne : ∀ i, (interior (cells i)).Nonempty)
    (hconn : ∀ i j : ι, Relation.ReflTransGen (fun i j => ∃ x, x ∈ cells i ∧ x ∈ cells j) i j)
    (R : matchedLocalPk degree cells →ₗ[ℝ] X)
    (hkill : ∀ p : matchedLocalPk degree cells, (∃ c : ℝ, ∀ i x, (p.val i).val x = c) → R p = 0 → p = 0) :
    kernelPositive (matchedEnergyAction (degree := degree) hc) R := by
  intro p hp
  change 0 < matchedEnergy (p : matchedLocalPk degree cells) (p : matchedLocalPk degree cells)
  apply lt_of_le_of_ne (matchedEnergy_self_nonneg _)
  intro hz
  have hconst := (matchedEnergy_kernel_constants hc hne hconn (p : matchedLocalPk degree cells)).mp hz.symm
  exact hp (Subtype.ext (hkill _ hconst p.property))

/-- Attained linear minimizers for the complete matched trace model. This
uses the proved positive root kernel, not an externally supplied solution. -/
theorem exists_matchedEnergy_fibreLift [Nonempty ι] {X : Type*} [AddCommGroup X] [Module ℝ X]
    (hc : ∀ i, IsCompact (cells i)) (hne : ∀ i, (interior (cells i)).Nonempty)
    (hconn : ∀ i j : ι, Relation.ReflTransGen (fun i j => ∃ x, x ∈ cells i ∧ x ∈ cells j) i j)
    (R : matchedLocalPk degree cells →ₗ[ℝ] X) (s : X →ₗ[ℝ] matchedLocalPk degree cells)
    (hs : ∀ x, R (s x) = x)
    (hkill : ∀ p : matchedLocalPk degree cells, (∃ c : ℝ, ∀ i x, (p.val i).val x = c) → R p = 0 → p = 0) :
    ∃ L : X →ₗ[ℝ] matchedLocalPk degree cells, ∀ x, minimizesFibre (matchedEnergyAction hc) R x (L x) := by
  letI := matchedLocalPk_finiteDimensional degree cells
  let hk := matchedEnergy_rootKernel_positive hc hne hconn R hkill
  exact ⟨finiteFibreLift (matchedEnergyAction hc) R s hk, fun x => finiteFibreLift_minimizes
    (matchedEnergyAction hc) (matchedEnergyAction_symm hc) (matchedEnergyAction_psd hc) R s hs hk x⟩

end RitzPk
