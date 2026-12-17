import RitzPk.Completion.Public.SuppliedLocalizedBank
import RitzPk.Completion.Public.SuppliedInsertionEstimates

/-!
# Structural and scalar consequences of the localized bank

Support remains inside O, while all source norms and Ritz stages live on
the actual supplied domains inside Omega. Only the fixed support's own
containment tail is used. These constants precede every grading pair.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedLocalized
open RitzMain.Analysis.Sobolev Set Filter AvailableScales
open scoped Topology Distributions ENNReal

variable {d q k : ℕ} {Ω O : TopologicalSpace.Opens (E d)}

def structuralConstants (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (H : HostSelection O B) (hd : 2≤d) (Q : InsertionBank B P H k hd) (ell : ℝ) :
    StructuralConstants d Ω where
  support := H.compact
  compact := H.compactness
  inside := fun x hx => P.originalInside (H.insideOriginal hx)
  signal := Q.constants.signal/Q.constants.reaction
  growth := Q.constants.gamma
  shape := Q.constants.shape
  sourceEnergy := Real.sqrt (Q.constants.energy^2*ell^(d-2))
  signal_pos := div_pos Q.constants.signal_pos Q.constants.reaction_pos
  growth_gt_one := Q.constants.gamma_gt_one
  shape_pos := Q.constants.shape_pos
  sourceEnergy_nonneg := Real.sqrt_nonneg _

variable {B : SuppliedMappedFamily Ω} {P : ControlledPolynomialSupply O B q}
  {H : HostSelection O B} {hd : 2≤d} {C : SuppliedNormalized.InsertionConstants}
  {κref : ℝ} {m n : ℕ}

theorem minimum_from_old (Q : Insertion B P H k hd C κref m n) :
    C.alpha*(B.mesh m).minDiameter*C.rho^n≤Q.replacement.mesh.minDiameter := by
  have hμ := (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh m)).1
  have hρ : C.rho^n≤1 := pow_le_one₀ C.rho_pos.le C.rho_lt_one.le
  have hα : C.alpha*C.rho^n≤1 := by
    calc
      _≤C.alpha*1 := mul_le_mul_of_nonneg_left hρ C.alpha_pos.le
      _≤1 := by simpa only [mul_one] using C.alpha_le_one
  apply (le_min ?_ ?_).trans Q.minimum
  · have hh := mul_le_mul_of_nonneg_right hα hμ.le
    nlinarith
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hostSize_bounds B H m).1 C.alpha_pos.le)
      (pow_pos C.rho_pos n).le

theorem energy_from_maximum (Q : Insertion B P H k hd C κref m n) :
    ‖H01_gradient (B.domain m) (H01_test _ Q.certificate.input)‖^2≤
      C.energy^2*((B.mesh m).maxDiameter)^(d-2)*(C.normBase^2)^n := by
  have hb := pow_le_pow_left₀ (Metric.diam_nonneg : 0≤hostSize B H m)
    (hostSize_bounds B H m).2 (d-2)
  have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg (C.energy*C.normBase^n))
  apply Q.energy.trans
  rw [SuppliedInsertion.square_norm_base] at hh
  rw [SuppliedInsertion.square_norm_base]
  exact hh.trans_eq (by ring)

theorem energy_decay (hd3 : 3≤d) (Q : Insertion B P H k hd C κref m n)
    {ell : ℝ} (hell : 0<ell)
    (ht : 0≤log₂ (ell/(B.mesh m).maxDiameter))
    (hgate : (max (log₂ (C.normBase^2)) 0+2)*(n:ℝ)≤
      log₂ (ell/(B.mesh m).maxDiameter)) :
    ‖H01_gradient (B.domain m) (H01_test _ Q.certificate.input)‖≤
      Real.sqrt (C.energy^2*ell^(d-2))*(1/2:ℝ)^n := by
  have hH := (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh m)).2
  have he : (1:ℝ)≤(d-2:ℕ) := by exact_mod_cast (show 1≤d-2 by omega)
  have hβ : 0<C.normBase^2 := sq_pos_of_pos (zero_lt_one.trans C.normBase_gt_one)
  apply norm_decay_of_squared_energy
    (delta := (B.mesh m).maxDiameter) (t := log₂ (ell/(B.mesh m).maxDiameter)) (q := 0)
    (d-2) n (norm_nonneg _) (sq_nonneg C.energy) hell hβ
  · simpa only [add_zero] using (recover_smaller_scale hell hH).symm
  · exact energy_from_maximum Q
  · have hh := mul_le_mul_of_nonneg_right he ht
    simpa only [add_zero] using hgate.trans (by simpa only [one_mul] using hh)

end RitzPk.Completion.Public.SuppliedLocalized
