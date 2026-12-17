import RitzPk.Interface.FullNodalExtension
import RitzPk.Interface.PatchEnergyAction
import RitzPk.Response.RelativeConvergence

/-!
Finite evaluation bounds for the entire matched polynomial field space.

The generators are the actual global cardinal polynomials on a fixed
affine mesh.  They need not be independent: different mass indices may
represent the same physical point, and no injectivity of that map is
assumed.  Reproduction uses the full cellwise degree-k lattice, so no
bubble or high-order face mode is discarded.

All constants below are explicit finite sums of the actual linear or
bilinear functional on these generators.  In particular, no desired
trace, energy, or reaction estimate is an input.  No degree-uniform or
mesh-uniform bound on these fixed constants is claimed.

Source-written continuation; not kernel checked in this environment.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

section FiniteCoefficients
variable {I H : Type*} [Fintype I] [AddCommGroup H] [Module ℝ H]

def finiteCoefficientLift (e : I → H) : (I → ℝ) →ₗ[ℝ] H where
  toFun q := ∑ i, q i • e i
  map_add' q r := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' a q := by simp [Finset.smul_sum,smul_smul]

def finiteLinearConstant (L : H →ₗ[ℝ] ℝ) (e : I → H) : ℝ :=
  ∑ i, |L (e i)|

theorem finiteLinearConstant_nonneg (L : H →ₗ[ℝ] ℝ) (e : I → H) :
    0 ≤ finiteLinearConstant L e :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem finiteLinearCoefficient_bound (L : H →ₗ[ℝ] ℝ) (e : I → H)
    (q : I → ℝ) (M : ℝ) (hq : ∀ i, |q i| ≤ M) :
    |L (finiteCoefficientLift e q)| ≤ finiteLinearConstant L e * M := by
  calc
    _ = |∑ i, q i * L (e i)| := by
      simp [finiteCoefficientLift,map_sum,map_smul,smul_eq_mul]
    _ ≤ ∑ i, |q i * L (e i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |L (e i)| * M := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,mul_comm (|q i|)]
      exact mul_le_mul_of_nonneg_left (hq i) (abs_nonneg _)
    _ = _ := by rw [finiteLinearConstant,Finset.sum_mul]

def finiteActionConstant (A : RealAction H) (e : I → H) : ℝ :=
  ∑ i, ∑ j, |A (e i) (e j)|

theorem finiteActionConstant_nonneg (A : RealAction H) (e : I → H) :
    0 ≤ finiteActionConstant A e :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

theorem finiteActionCoefficient_bound (A : RealAction H) (e : I → H)
    (q r : I → ℝ) (M N : ℝ) (hM : 0 ≤ M)
    (hq : ∀ i, |q i| ≤ M) (hr : ∀ i, |r i| ≤ N) :
    |A (finiteCoefficientLift e q) (finiteCoefficientLift e r)| ≤
      finiteActionConstant A e * (M*N) := by
  let L : H →ₗ[ℝ] ℝ := A.flip (finiteCoefficientLift e r)
  have hleft := finiteLinearCoefficient_bound L e q M hq
  have hright (i : I) := finiteLinearCoefficient_bound (A (e i)) e r N hr
  have hsum : finiteLinearConstant L e ≤ finiteActionConstant A e * N := by
    calc
      _ ≤ ∑ i, finiteLinearConstant (A (e i)) e * N := by
        apply Finset.sum_le_sum
        intro i hi
        exact hright i
      _ = _ := by simp [finiteActionConstant,finiteLinearConstant,Finset.sum_mul]
  change |A (finiteCoefficientLift e q) (finiteCoefficientLift e r)| ≤ _ at hleft
  calc
    _ ≤ finiteLinearConstant L e * M := hleft
    _ ≤ (finiteActionConstant A e * N) * M := mul_le_mul_of_nonneg_right hsum hM
    _ = _ := by ring

end FiniteCoefficients

section PositiveFunctional
variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

/-- The finite algebraic Riesz representative for a genuinely positive
form gives a concrete bound for any fixed scalar functional. -/
def positiveFunctionalRadius (A : RealAction X) (hA : actionPositive A)
    (L : X →ₗ[ℝ] ℝ) : ℝ :=
  Real.sqrt (A ((positiveActionEquiv A hA).symm L) ((positiveActionEquiv A hA).symm L))

theorem positiveFunctionalRadius_nonneg (A : RealAction X) (hA : actionPositive A)
    (L : X →ₗ[ℝ] ℝ) : 0 ≤ positiveFunctionalRadius A hA L := Real.sqrt_nonneg _

theorem positiveFunctional_bound (A : RealAction X) (hA : actionPositive A)
    (hs : actionSymmetric A) (L : X →ₗ[ℝ] ℝ) (x : X) :
    |L x| ≤ positiveFunctionalRadius A hA L * Real.sqrt (A x x) := by
  let r := (positiveActionEquiv A hA).symm L
  have hr : A r x = L x := by
    have he := congrArg (fun f : Module.Dual ℝ X => f x)
      ((positiveActionEquiv A hA).apply_symm_apply L)
    simpa only [positiveActionEquiv_apply,r] using he
  have hpr : 0 ≤ A r r := actionPositive_psd A hA r
  have hpx : 0 ≤ A x x := actionPositive_psd A hA x
  have hcs := action_cauchy_sq A hs (actionPositive_psd A hA) r x
  rw [hr] at hcs
  have he : (positiveFunctionalRadius A hA L * Real.sqrt (A x x))^2 = A r r*A x x := by
    rw [mul_pow,positiveFunctionalRadius,Real.sq_sqrt hpr,Real.sq_sqrt hpx]
  have hnonneg : 0 ≤ positiveFunctionalRadius A hA L * Real.sqrt (A x x) :=
    mul_nonneg (positiveFunctionalRadius_nonneg A hA L) (Real.sqrt_nonneg _)
  rw [← he,← sq_abs (L x)] at hcs
  nlinarith [abs_nonneg (L x)]

end PositiveFunctional

variable {d k : ℕ}
variable (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (V : Finset (E d))

/-- One actual matched global cardinal field.  Its coefficient is shared
on every incident cell, using equality of the physical affine hats. -/
def globalCardinalField (a : MassIndex ↥V k) :
    matchedLocalPk (fun _ : simplicialTopCells R => k) (simplicialTopCellHull R) :=
  ⟨fun s => ⟨fun x => ∏ v, cardinalFactor (mass a v) ((k:ℝ)*cellHat R V s v x),by
    exact
      mass_cardinal_mem a (fun v => (k:ℝ) • cellHat R V s v)⟩,by
    intro s t x hs ht
    change (∏ v, cardinalFactor (mass a v) ((k:ℝ)*cellHat R V s v x)) =
      ∏ v, cardinalFactor (mass a v) ((k:ℝ)*cellHat R V t v x)
    have he (v : ↥V) : cellHat R V s v x = cellHat R V t v x :=
      cellHat_shared R V s t v ⟨hs,ht⟩
    simp_rw [he]⟩

/-- This finite coefficient map is exactly the existing global
interpolant when the coefficients are actual physical node values. -/
def globalCoefficientInterpolation : (MassIndex ↥V k → ℝ) →ₗ[ℝ]
    matchedLocalPk (fun _ : simplicialTopCells R => k) (simplicialTopCellHull R) :=
  finiteCoefficientLift (globalCardinalField (k := k) R V)

theorem globalPkInterpolant_coefficients (u : E d → ℝ) :
    globalPkInterpolant (k := k) R V u =
      globalCoefficientInterpolation R V (fun a => u (globalLatticeNode V a)) := by
  ext s x
  simp [globalPkInterpolant,globalCellInterpolant,globalCoefficientInterpolation,
    finiteCoefficientLift,globalCardinalField,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

/-- The actual glued representative is bounded everywhere: on every
cell by the hypothesis and away from the entire mesh by its zero value. -/
theorem gluedPk_abs_le {ι : Type*} {degree : ι → ℕ} {cells : ι → Set (E d)}
    (p : matchedLocalPk degree cells) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ i x, x ∈ cells i → |(p.val i).val x| ≤ M) (x : E d) :
    |gluedPk p x| ≤ M := by
  by_cases hx : ∃ i, x ∈ cells i
  · obtain ⟨i,hi⟩ := hx
    rw [gluedPk_on_cell p i hi]
    exact hp i x hi
  · rw [gluedPk_zero_outside_union p (fun h => hx (mem_iUnion.mp h)),abs_zero]
    exact hM

/-- Full cell lattice unisolvence proves reproduction of every matched
field, including all interior and facet polynomial modes. -/
theorem globalPkInterpolant_glued
    (hV : ∀ s : simplicialTopCells R, (s.val : Set (E d)) ⊆ V)
    (hk : 0 < k)
    (p : matchedLocalPk (fun _ : simplicialTopCells R => k) (simplicialTopCellHull R)) :
    globalPkInterpolant R V (gluedPk p) = p := by
  apply Subtype.ext
  funext s
  apply latticeEval_injective (cellBasis R s) hk
  funext a
  change (globalCellInterpolant (k := k) R V s (gluedPk p)).val
      (latticeNode (cellBasis R s) a) = (p.val s).val (latticeNode (cellBasis R s) a)
  rw [globalCellInterpolant_node R V hV hk s (gluedPk p) a]
  apply gluedPk_on_cell p s
  have hnode := latticeNode_mem (cellBasis R s) hk a
  simpa only [cellBasis,range_physicalTopCellBasis,simplicialTopCellHull] using hnode

/-- A fixed linear functional on the whole matched field space has an
explicit bound from actual nodal evaluations.  The probe is unrestricted
on every outer face. -/
theorem matchedLinearEvaluation_bound
    (hV : ∀ s : simplicialTopCells R, (s.val : Set (E d)) ⊆ V)
    (hk : 0 < k)
    (L : matchedLocalPk (fun _ : simplicialTopCells R => k) (simplicialTopCellHull R) →ₗ[ℝ] ℝ)
    (p : matchedLocalPk (fun _ : simplicialTopCells R => k) (simplicialTopCellHull R))
    (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ i x, x ∈ simplicialTopCellHull R i → |(p.val i).val x| ≤ M) :
    |L p| ≤ finiteLinearConstant L (globalCardinalField (k := k) R V) * M := by
  have he : p = finiteCoefficientLift (globalCardinalField (k := k) R V)
      (fun a => gluedPk p (globalLatticeNode V a)) :=
    (globalPkInterpolant_glued R V hV hk p).symm.trans
      (globalPkInterpolant_coefficients R V (gluedPk p))
  rw [he]
  apply finiteLinearCoefficient_bound L (globalCardinalField (k := k) R V) (fun a => gluedPk p (globalLatticeNode V a)) M
  intro a
  exact gluedPk_abs_le p M hM hp _

end RitzPk
