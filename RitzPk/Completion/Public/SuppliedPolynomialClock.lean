import RitzPk.Completion.Public.SuppliedPowerClock

/-!+# Literal linear clocks from the original subpower minimum

M04 can spend any exponent p strictly between one and nu. The supplied
subpower assumption provides a lower bound on the actual old minimum,
which is also a lower bound on every actual original host diameter.
The dimensional normalization by ell is explicit. This file constructs
only the numerical clock; the actual localized physical bank and the
normalized child meshes are supplied by separate proved producers.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedPolynomial
open RitzMain.Analysis.Sobolev (E)
open Set Filter AvailableScales SuppliedPower
open RitzMain.Analysis.ScaleSelection
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Physical units are retained when the subpower coefficient is put
into the normalized host budget. -/
theorem normalized_power_identity {ell H a p : ℝ}
    (hell : 0<ell) (hH : 0<H) :
    (a*ell^(p-1))*ell*(H/ell)^p=a*H^p := by
  calc
    _=a*(Real.exp (Real.log ell*(p-1))*Real.exp (Real.log ell)*
        Real.exp ((Real.log H-Real.log ell)*p)) := by
      rw [Real.rpow_def_of_pos hell,Real.rpow_def_of_pos (div_pos hH hell),
        Real.log_div hH.ne' hell.ne',Real.exp_log hell]
      ring
    _=a*Real.exp (Real.log H*p) := by
      rw [←Real.exp_add,←Real.exp_add]
      congr 2
      ring
    _=a*H^p := by rw [Real.rpow_def_of_pos hH]

structure Clock (B : SuppliedMappedFamily Ω)
    (ell Λ ν α ρ β : ℝ) (onset : ℕ) where
  (exponent coefficient : ℝ)
  exponent_gt_one : 1<exponent
  exponent_lt_nu : exponent<ν
  coefficient_pos : 0<coefficient
  linear : LinearClock B ell Λ ν exponent α coefficient ρ β onset
  oldPower : ∀J,
    coefficient*ell*((B.mesh (linearLevel linear.offset linear.slope J)).maxDiameter/ell)^exponent≤
      (B.mesh (linearLevel linear.offset linear.slope J)).minDiameter

/-- The supplied family and all structural bases precede grading. Only
the permitted intermediate exponent, slope and finite onset depend on it. -/
theorem clock_exists (hd : 2≤ d) (B : SuppliedMappedFamily Ω)
    (ell Λ ν α ρ β : ℝ) (hell : 0<ell) (hΛ : 0<Λ) (hν : 1<ν)
    (hα : 0<α) (hρ : 0<ρ) (hρ1 : ρ<1)
    (D : DyadicSupply B ell) (subpower : B.Subpower) (onset : ℕ) :
    Nonempty (Clock B ell Λ ν α ρ β onset) := by
  let p : ℝ := (1+ν)/2
  have hp : 1<p := by dsimp only [p]; linarith
  have hpν : p<ν := by dsimp only [p]; linarith
  obtain ⟨a,ha,hold⟩ := subpower p hp
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hold
  let a₀ : ℝ := a*ell^(p-1)
  have ha₀ : 0<a₀ := mul_pos ha (Real.rpow_pos_of_pos hell _)
  obtain ⟨W⟩ := linear_clock_exists hd B ell Λ ν p α a₀ ρ β
    hell hΛ hpν hα ha₀ hρ hρ1 D (max onset m₀)
  let W₀ : LinearClock B ell Λ ν p α a₀ ρ β onset := {
    offset := W.offset
    slope := W.slope
    slope_pos := W.slope_pos
    ready := fun J => (le_max_left _ _).trans (W.ready J)
    time_nonneg := W.time_nonneg
    hostMinimum := W.hostMinimum
    energyGate := W.energyGate
    linearConstant := W.linearConstant
    linearConstant_pos := W.linearConstant_pos
    linearTime := W.linearTime }
  refine ⟨{
    exponent := p,coefficient := a₀,exponent_gt_one := hp,
    exponent_lt_nu := hpν,coefficient_pos := ha₀,linear := W₀,oldPower := ?_ }⟩
  intro J
  have htail := hm₀ _ ((le_max_right _ _).trans (W.ready J))
  have hH := (Geometry.FixedChart.diameters_pos (by omega : 0<d)
    (B.mesh (linearLevel W.offset W.slope J))).2
  simpa only [W₀,a₀,normalized_power_identity hell hH] using! htail

/-- Both terms of the physical minimum are paid. The old power premise
is not silently discarded when the host is replaced. -/
theorem actual_minimum_budget (hd : 2≤ d) (B : SuppliedMappedFamily Ω)
    {ell Λ ν α ρ β : ℝ} {onset : ℕ}
    (W : Clock B ell Λ ν α ρ β onset)
    (hα : 0<α) (hα1 : α≤1) (hρ : 0<ρ) (hρ1 : ρ≤1)
    (J : ℕ) {s μ : ℝ}
    (hs : (B.mesh (linearLevel W.linear.offset W.linear.slope J)).minDiameter≤ s)
    (hmin : min (B.mesh (linearLevel W.linear.offset W.linear.slope J)).minDiameter
      (α*s*ρ^J)≤μ) :
    Λ*((B.mesh (linearLevel W.linear.offset W.linear.slope J)).maxDiameter)^ν≤μ := by
  let old := B.mesh (linearLevel W.linear.offset W.linear.slope J)
  have hμ : 0<old.minDiameter :=
    (Geometry.FixedChart.diameters_pos (by omega : 0<d) old).1
  have hρJ : ρ^J≤1 := pow_le_one₀ hρ.le hρ1
  have hαρ : α*ρ^J≤1 := by
    calc
      _≤α*1 := mul_le_mul_of_nonneg_left hρJ hα.le
      _≤1 := by simpa only [mul_one] using hα1
  have hpower := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (W.oldPower J) hα.le) (pow_pos hρ J).le
  have hgrade : Λ*old.maxDiameter^ν≤α*old.minDiameter*ρ^J := by
    apply (W.linear.hostMinimum J).trans
    convert hpower using 1 <;> ring
  apply (le_min ?_ ?_).trans hmin
  · apply hgrade.trans
    have h := mul_le_mul_of_nonneg_right hαρ hμ.le
    nlinarith
  · exact hgrade.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs hα.le) (pow_pos hρ J).le)

end RitzPk.Completion.Public.SuppliedPolynomial
