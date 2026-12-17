import RitzPk.LocalPointwise
import RitzMain.Analysis.LpZeroExtension
import RitzMain.Analysis.H01Closure

/-!
# Local energy for arbitrary H₀¹ data

Pass to the closure of the graph of compactly supported smooth tests.
The measurable set in the estimate can be a closed mapped cell.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.LocalEnergy
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric InnerProductSpace
open scoped ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem lp_sq {V : Type} [NormedAddCommGroup V] {μ : Measure (E d)} (f : Lp V 2 μ) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  have hf := Lp.aestronglyMeasurable f
  rw [Lp.norm_def,toReal_eLpNorm hf,lpNorm_eq_integral_norm_rpow_toReal
    (by norm_num) (by norm_num) hf]
  norm_num
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg _))]

theorem restricted_sq (S : Set (E d)) (f : FunctionL2 d) :
    ‖restrictL2 S f‖^2 = ∫ x in S, (f x)^2 := by
  rw [lp_sq]
  apply integral_congr_ae
  filter_upwards [restrictL2_coeFn S f] with x hx
  rw [hx,Real.norm_eq_abs,sq_abs]

variable {a : E d} {R b A : ℝ} {S : Set (E d)}

theorem Weight.local_bound (hd : 2 ≤ d) (w : Weight Ω a R b A)
    (hS : S ⊆ closedBall a R) (hs : MeasurableSet S) (u : H01 Ω) :
    (∫ x in S, (H01_value Ω u x)^2) ≤ 32*A*R^2*‖H01_gradient Ω u‖^2 := by
  let D : Set (GraphL2 d) := {q | ‖restrictL2 S q.1‖^2 ≤ 32*A*R^2*‖q.2‖^2}
  have hclosed : IsClosed D := isClosed_le
    ((((restrictL2 S).continuous.comp continuous_fst).norm).pow 2)
    (continuous_const.mul (continuous_snd.norm.pow 2))
  have hsub : Set.range (testPairLinear Ω) ⊆ D := by
    rintro _ ⟨φ, rfl⟩
    change ‖restrictL2 S (testPairLinear Ω φ).1‖^2 ≤ 32*A*R^2*‖(testPairLinear Ω φ).2‖^2
    rw [restricted_sq, lp_sq]
    have hf := (testPairLinear_value_ae Ω φ).filter_mono
      (ae_mono (Measure.restrict_le_self (s := S)))
    have hg := testPairLinear_gradient_ae Ω φ
    convert! w.integral hd hS hs φ using 1
    · apply integral_congr_ae
      filter_upwards [hf] with x hx
      rw [hx]
    · congr 1
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx]
  rw [← restricted_sq]
  exact (hclosed.closure_subset_iff.mpr hsub) u.property

theorem high (hd : 3 ≤ d) (hR : 0 < R) (hS : S ⊆ closedBall a R)
    (hs : MeasurableSet S) (u : H01 Ω) :
    (∫ x in S, (H01_value Ω u x)^2) ≤ 32*R^2*‖H01_gradient Ω u‖^2 := by
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have w : Weight Ω a R 0 1 := ⟨hR,le_rfl,by rw [inv_one]; linarith,
    fun x _ => by norm_num [numer]⟩
  simpa only [mul_one] using w.local_bound (by omega) hS hs u

end RitzPk.LocalEnergy
