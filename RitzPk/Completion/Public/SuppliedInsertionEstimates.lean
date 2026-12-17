import RitzPk.Completion.Public.SuppliedNormalizedBank
import RitzPk.Completion.Core.SuppliedScaleClock
import RitzPk.Completion.Geometry.FixedChartBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Filter AvailableScales
open scoped Topology Distributions ENNReal

namespace SignedStageCertificate
variable {d : ℕ} {T : TrialStage d} {K : Set (E d)} {s s' r : ℝ}

/-- Retain the input and the dual; only the displayed lower signal is
weakened. Actual Ritz output is unchanged. -/
def weakenSignal (Z : SignedStageCertificate T K s r) (hs : s'≤s) :
    SignedStageCertificate T K s' r where
  input := Z.input
  support := Z.support
  unit := Z.unit
  dual := Z.dual
  signal_bound := hs.trans Z.signal_bound
  allProbe := Z.allProbe

@[simp] theorem output_weakenSignal (Z : SignedStageCertificate T K s r)
    (hs : s'≤s) (hd : 2≤d) : (Z.weakenSignal hs).output hd=Z.output hd := rfl

end SignedStageCertificate

namespace Public.SuppliedInsertion
open SuppliedNormalized
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {B : SuppliedMappedFamily Ω} {N : NormalizedSupply B}
  {C : InsertionConstants} {m n : ℕ}

theorem host_size_bounds :
    (B.mesh m).minDiameter≤hostSize B N m ∧
      hostSize B N m≤(B.mesh m).maxDiameter :=
  Geometry.FixedChart.cell_diameter_bounds (B.mesh m) (N.host m)

theorem minimum_from_old (hd : 2≤d) (P : Insertion B N k C m n) :
    C.alpha*(B.mesh m).minDiameter*C.rho^n≤P.replacement.mesh.minDiameter := by
  have hμ := (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh m)).1
  have hp : C.rho^n≤1 := pow_le_one₀ C.rho_pos.le C.rho_lt_one.le
  have ha : C.alpha*C.rho^n≤1 := by
    calc
      _ ≤ C.alpha*1 := mul_le_mul_of_nonneg_left hp C.alpha_pos.le
      _ ≤ 1 := by simpa only [mul_one] using C.alpha_le_one
  apply (le_min ?_ ?_).trans P.minimum
  · have hh := mul_le_mul_of_nonneg_right ha hμ.le
    nlinarith
  · have hh := mul_le_mul_of_nonneg_left (host_size_bounds (B := B) (N := N) (m := m)).1
      C.alpha_pos.le
    exact mul_le_mul_of_nonneg_right hh (pow_pos C.rho_pos n).le

theorem square_norm_base (energy base : ℝ) (n : ℕ) :
    (energy*base^n)^2=energy^2*(base^2)^n := by
  rw [mul_pow,←pow_mul,Nat.mul_comm n 2,pow_mul]

theorem energy_from_maximum (P : Insertion B N k C m n) :
    ‖H01_gradient (B.domain m) (H01_test _ P.certificate.input)‖^2≤
      C.energy^2*((B.mesh m).maxDiameter)^(d-2)*(C.normBase^2)^n := by
  have hs : 0≤hostSize B N m := Metric.diam_nonneg
  have hb := pow_le_pow_left₀ hs (host_size_bounds (B := B) (N := N) (m := m)).2 (d-2)
  have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg (C.energy*C.normBase^n))
  apply P.energy.trans
  rw [square_norm_base] at hh
  convert hh using 1 <;> ring

/-- One fixed energy constant, independent of any grading window or
selected original index, works whenever the numerical time gate holds. -/
theorem energy_decay (hd3 : 3≤d) (P : Insertion B N k C m n)
    {ell : ℝ} (hell : 0<ell)
    (ht : 0≤log₂ (ell/(B.mesh m).maxDiameter))
    (hgate : (max (log₂ (C.normBase^2)) 0+2)*(n : ℝ)≤
      log₂ (ell/(B.mesh m).maxDiameter)) :
    ‖H01_gradient (B.domain m) (H01_test _ P.certificate.input)‖≤
      Real.sqrt (C.energy^2*ell^(d-2))*(1/2 : ℝ)^n := by
  have hH := (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh m)).2
  have he : (1 : ℝ)≤(d-2 : ℕ) := by exact_mod_cast (show 1≤d-2 by omega)
  have hβ : 0<C.normBase^2 := sq_pos_of_pos (zero_lt_one.trans C.normBase_gt_one)
  apply norm_decay_of_squared_energy
    (delta := (B.mesh m).maxDiameter) (t := log₂ (ell/(B.mesh m).maxDiameter)) (q := 0)
    (d-2) n (norm_nonneg _) (sq_nonneg C.energy) hell hβ
  · simpa only [add_zero] using (recover_smaller_scale hell hH).symm
  · exact energy_from_maximum P
  · have hh := mul_le_mul_of_nonneg_right he ht
    simpa only [add_zero] using hgate.trans (by simpa only [one_mul] using hh)

end Public.SuppliedInsertion
end RitzPk.Completion
