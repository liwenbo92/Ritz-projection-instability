import RitzPk.Completion.Public.SuppliedScheduleInterface
import RitzPk.Completion.Public.SuppliedWindowClock

/-!
# Literal linear and floor clocks for original supplied hosts

The exponent spent on the host term is exactly nu-r (or nu-p).
No extra loss is charged to an already graded old minimum. The floor
clock processes every sufficiently late original member in its original
order. These are scalar producer lemmas, not new original premises.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedPower
open RitzMain.Analysis.Sobolev (E)
open Filter Set AvailableScales RitzMain.Analysis.ScaleSelection
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def hostCost (ell Λ α a ν : ℝ) : ℝ :=
  Real.log Λ+(ν-1)*Real.log ell-Real.log (α*a)

/-- Exact physical units and the original host exponent are retained. -/
theorem host_budget {ell H Λ α a ρ r ν : ℝ} (n : ℕ)
    (hell : 0<ell) (hH : 0<H) (hΛ : 0<Λ) (hα : 0<α) (ha : 0<a) (hρ : 0<ρ)
    (hpaid : hostCost ell Λ α a ν+(-Real.log ρ)*(n : ℝ)≤
      (ν-r)*SuppliedScale.time ell H) :
    Λ*H^ν≤α*a*ell*(H/ell)^r*ρ^n := by
  have ht : SuppliedScale.time ell H=Real.log ell-Real.log H := by
    rw [SuppliedScale.time,Real.log_div hell.ne' hH.ne']
  have hp : Real.log Λ+Real.log H*ν≤
      Real.log (α*a)+Real.log ell+(Real.log H-Real.log ell)*r+(n : ℝ)*Real.log ρ := by
    rw [ht] at hpaid
    dsimp only [hostCost] at hpaid
    nlinarith
  calc
    _=Real.exp (Real.log Λ+Real.log H*ν) := by
      rw [Real.exp_add,Real.exp_log hΛ,Real.rpow_def_of_pos hH]
    _≤ Real.exp (Real.log (α*a)+Real.log ell+
        (Real.log H-Real.log ell)*r+(n : ℝ)*Real.log ρ) := Real.exp_le_exp.mpr hp
    _=α*a*ell*(H/ell)^r*ρ^n := by
      rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (mul_pos hα ha),
        Real.exp_log hell,Real.exp_nat_mul,Real.exp_log hρ,
        Real.rpow_def_of_pos (div_pos hH hell),Real.log_div hH.ne' hell.ne']

theorem dyadic_time {ell c : ℝ} (hell : 0<ell) (hc : 0<c) (m : ℕ) :
    SuppliedScale.time ell (c*ell*dyadic m)=(m : ℝ)*Real.log 2-Real.log c := by
  rw [SuppliedScale.time,Real.log_div hell.ne'
    (mul_pos (mul_pos hc hell) (dyadic_pos m)).ne',
    Real.log_mul (mul_pos hc hell).ne' (dyadic_pos m).ne',
    Real.log_mul hc.ne' hell.ne',NearUniform.dyadic_eq_exp₂,exp₂,Real.log_exp]
  ring

theorem dyadic_time_bounds (hd : 2≤ d) (B : SuppliedMappedFamily Ω)
    {ell : ℝ} (hell : 0<ell) (D : DyadicSupply B ell) (m : ℕ) (hm : D.start≤ m) :
    (m : ℝ)*Real.log 2-Real.log D.upper≤ SuppliedScale.time ell (B.mesh m).maxDiameter ∧
    SuppliedScale.time ell (B.mesh m).maxDiameter≤(m : ℝ)*Real.log 2-Real.log D.lower := by
  have hH := (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh m)).2
  have hs := D.sizes m hm
  constructor
  · have h := Real.log_le_log (div_pos hell (mul_pos (mul_pos D.upper_pos hell) (dyadic_pos m)))
      (div_le_div_of_nonneg_left hell.le hH hs.2)
    change SuppliedScale.time ell (D.upper*ell*dyadic m)≤_ at h
    simpa only [dyadic_time hell D.upper_pos m] using! h
  · have h := Real.log_le_log (div_pos hell hH)
      (div_le_div_of_nonneg_left hell.le (mul_pos (mul_pos D.lower_pos hell) (dyadic_pos m)) hs.1)
    change _≤ SuppliedScale.time ell (D.lower*ell*dyadic m) at h
    simpa only [dyadic_time hell D.lower_pos m] using! h

structure LinearClock (B : SuppliedMappedFamily Ω) (ell Λ ν r α a ρ β : ℝ)
    (onset : ℕ) where
  (offset slope : ℕ)
  slope_pos : 1≤ slope
  ready : ∀ (J : ℕ),onset≤ linearLevel offset slope J
  time_nonneg : ∀ (J : ℕ),0≤ log₂ (ell/(B.mesh (linearLevel offset slope J)).maxDiameter)
  hostMinimum : ∀ (J : ℕ),Λ*((B.mesh (linearLevel offset slope J)).maxDiameter)^ν≤
    α*a*ell*((B.mesh (linearLevel offset slope J)).maxDiameter/ell)^r*ρ^J
  energyGate : ∀ (J : ℕ),(max (log₂ β) 0+2)*(J : ℝ)≤
    log₂ (ell/(B.mesh (linearLevel offset slope J)).maxDiameter)
  linearConstant : ℝ
  linearConstant_pos : 0<linearConstant
  linearTime : ∀ (J : ℕ),log₂ (ell/(B.mesh (linearLevel offset slope J)).maxDiameter)≤
    linearConstant*(1+(J : ℝ))

/-- The slope pays exactly nu-r. All source generations remain J. -/
theorem linear_clock_exists (hd : 2≤ d) (B : SuppliedMappedFamily Ω)
    (ell Λ ν r α a ρ β : ℝ) (hell : 0<ell) (hΛ : 0<Λ) (hgap : r<ν)
    (hα : 0<α) (ha : 0<a) (hρ : 0<ρ) (hρ1 : ρ<1)
    (D : DyadicSupply B ell) (onset : ℕ) :
    Nonempty (LinearClock B ell Λ ν r α a ρ β onset) := by
  let v : ℝ := ν-r
  let b : ℝ := -Real.log ρ
  let e : ℝ := (max (log₂ β) 0+2)*Real.log 2
  let T : ℝ := 1+max (hostCost ell Λ α a ν/v) 0
  let S : ℝ := 1+b/v+e
  have hv : 0<v := sub_pos.mpr hgap
  have hb : 0<b := neg_pos.mpr (Real.log_neg hρ hρ1)
  have he : 0<e := mul_pos (by linarith [le_max_right (log₂ β) 0]) log_two_pos
  have hT : 0<T := by dsimp only [T]; linarith [le_max_right (hostCost ell Λ α a ν/v) 0]
  have hS : 0<S := by dsimp only [S]; positivity
  obtain ⟨offset₀,hoff₀⟩ := exists_nat_gt ((T+Real.log D.upper)/Real.log 2)
  obtain ⟨slope,hslope⟩ := exists_nat_gt (max 1 (S/Real.log 2))
  let offset : ℕ := max onset (max D.start offset₀)
  have hslope1 : 1≤ slope := by exact_mod_cast (le_max_left _ _).trans hslope.le
  have hoff : T+Real.log D.upper≤(offset : ℝ)*Real.log 2 := by
    have h := (div_le_iff₀ log_two_pos).mp hoff₀.le
    have h' : (offset₀ : ℝ)≤ offset := by exact_mod_cast (le_max_right D.start offset₀).trans (le_max_right onset _)
    exact h.trans (mul_le_mul_of_nonneg_right h' log_two_pos.le)
  have hs : S≤(slope : ℝ)*Real.log 2 :=
    (div_le_iff₀ log_two_pos).mp ((le_max_right _ _).trans hslope.le)
  have hready (J : ℕ) : onset≤ linearLevel offset slope J :=
    (le_max_left _ _).trans (Nat.le_add_right _ _)
  have hdyadic (J : ℕ) : D.start≤ linearLevel offset slope J :=
    ((le_max_left D.start offset₀).trans (le_max_right onset _)).trans (Nat.le_add_right _ _)
  have htime (J : ℕ) : T+S*(J : ℝ)≤
      SuppliedScale.time ell (B.mesh (linearLevel offset slope J)).maxDiameter := by
    have ht := (dyadic_time_bounds hd B hell D _ (hdyadic J)).1
    have hmul := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg J : (0:ℝ) ≤ J)
    refine le_trans ?_ ht
    simp only [linearLevel,Nat.cast_add,Nat.cast_mul]
    linarith only [hoff,hmul]
  have hnonneg (J : ℕ) : 0≤ SuppliedScale.time ell
      (B.mesh (linearLevel offset slope J)).maxDiameter :=
    (hT.le.trans (le_add_of_nonneg_right (mul_nonneg hS.le (Nat.cast_nonneg J)))).trans (htime J)
  let C : ℝ := 1+|(offset : ℝ)-log₂ D.lower|+(slope : ℝ)
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨{
    offset := offset,slope := slope,slope_pos := hslope1,ready := hready,
    time_nonneg := fun J => div_nonneg (hnonneg J) log_two_pos.le,
    hostMinimum := ?_,energyGate := ?_,linearConstant := C,
    linearConstant_pos := hC,linearTime := ?_ }⟩
  · intro J
    apply host_budget J hell
      (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh _)).2 hΛ hα ha hρ
    have hcost : hostCost ell Λ α a ν≤ v*T := by
      have hh : hostCost ell Λ α a ν/v≤ T := by dsimp only [T]; linarith [le_max_left (hostCost ell Λ α a ν/v) 0]
      nlinarith [(div_le_iff₀ hv).mp hh]
    have hbs : b≤ v*S := by
      have hid : v*(b/v)=b := by field_simp [hv.ne']
      dsimp only [S]
      nlinarith [mul_pos hv he]
    have hm := mul_le_mul_of_nonneg_right hbs (Nat.cast_nonneg J : (0:ℝ) ≤ J)
    have ht := mul_le_mul_of_nonneg_left (htime J) hv.le
    dsimp only [v,b] at *
    nlinarith
  · intro J
    apply (le_div_iff₀ log_two_pos).mpr
    have hes : e≤ S := by dsimp only [S]; linarith [div_pos hb hv]
    have hm := mul_le_mul_of_nonneg_right hes (Nat.cast_nonneg J : (0:ℝ) ≤ J)
    have ht := htime J
    dsimp only [e,SuppliedScale.time] at *
    nlinarith
  · intro J
    have ht := (dyadic_time_bounds hd B hell D _ (hdyadic J)).2
    have hdiv := div_le_div_of_nonneg_right ht log_two_pos.le
    have hid : ((linearLevel offset slope J : ℕ) : ℝ)*Real.log 2/Real.log 2-
        Real.log D.lower/Real.log 2=(offset : ℝ)-log₂ D.lower+(slope : ℝ)*(J : ℝ) := by
      simp only [linearLevel,Nat.cast_add,Nat.cast_mul,log₂]
      field_simp [log_two_pos.ne']
      ring
    rw [sub_div,hid] at hdiv
    change log₂ (ell/(B.mesh _).maxDiameter)≤_ at hdiv
    have h0 := le_abs_self ((offset : ℝ)-log₂ D.lower)
    have h1 := mul_nonneg (abs_nonneg ((offset : ℝ)-log₂ D.lower)) (Nat.cast_nonneg J : (0:ℝ) ≤ J)
    dsimp only [C]
    nlinarith [(Nat.cast_nonneg slope : (0:ℝ) ≤ slope),(Nat.cast_nonneg J : (0:ℝ) ≤ J)]

structure FloorClock (B : SuppliedMappedFamily Ω) (ell Λ ν p α a ρ β : ℝ)
    (onset : ℕ) where
  start : ℕ
  ready : onset≤ start
  delta : ℝ
  delta_pos : 0<delta
  time_nonneg : ∀ (j : ℕ),0≤ SuppliedScale.time ell (B.mesh (start+j)).maxDiameter
  depthPositive : ∀ (j : ℕ),1≤⌊delta*SuppliedScale.time ell (B.mesh (start+j)).maxDiameter⌋₊
  minimumBudget : ∀ (j : ℕ),Λ*((B.mesh (start+j)).maxDiameter)^ν≤
    α*a*ell*((B.mesh (start+j)).maxDiameter/ell)^p*
      ρ^⌊delta*SuppliedScale.time ell (B.mesh (start+j)).maxDiameter⌋₊
  energyGate : ∀ (j : ℕ),(max (log₂ β) 0+2)*
      (⌊delta*SuppliedScale.time ell (B.mesh (start+j)).maxDiameter⌋₊ : ℝ)≤
    log₂ (ell/(B.mesh (start+j)).maxDiameter)

theorem floor_clock_exists (hd : 2≤ d) (B : SuppliedMappedFamily Ω)
    (ell Λ ν p α a ρ β : ℝ) (hell : 0<ell) (hΛ : 0<Λ) (hgap : p<ν)
    (hα : 0<α) (ha : 0<a) (hρ : 0<ρ) (hρ1 : ρ<1) (onset : ℕ) :
    Nonempty (FloorClock B ell Λ ν p α a ρ β onset) := by
  let v : ℝ := ν-p
  let b : ℝ := -Real.log ρ
  let e : ℝ := (max (log₂ β) 0+2)*Real.log 2
  have hv : 0<v := sub_pos.mpr hgap
  have hb : 0<b := neg_pos.mpr (Real.log_neg hρ hρ1)
  have he : 0<e := mul_pos (by linarith [le_max_right (log₂ β) 0]) log_two_pos
  let δ : ℝ := min (v/(2*b)) (1/e)
  have hδ : 0<δ := lt_min (div_pos hv (by positivity)) (div_pos zero_lt_one he)
  have hδb : δ*b≤ v/2 := by
    have h := (le_div_iff₀ (by positivity : 0<2*b)).mp (min_le_left (v/(2*b)) (1/e))
    nlinarith
  have hδe : δ*e≤1 := (le_div_iff₀ he).mp (min_le_right (v/(2*b)) (1/e))
  let T : ℝ := max 1 (max (2*hostCost ell Λ α a ν/v) (2/δ))
  have hT : 0<T := zero_lt_one.trans_le (le_max_left _ _)
  have hfine := SuppliedScale.time_tendsto hell
    (fun m => (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh m)).2) B.fine
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (hfine.eventually (eventually_ge_atTop T))
  let start : ℕ := max onset m₀
  have ht (j : ℕ) : T≤ SuppliedScale.time ell (B.mesh (start+j)).maxDiameter :=
    hm₀ _ ((le_max_right _ _).trans (Nat.le_add_right _ _))
  have hnonneg (j : ℕ) : 0≤ SuppliedScale.time ell (B.mesh (start+j)).maxDiameter := hT.le.trans (ht j)
  have hfloor (j : ℕ) : (⌊δ*SuppliedScale.time ell (B.mesh (start+j)).maxDiameter⌋₊ : ℝ)≤
      δ*SuppliedScale.time ell (B.mesh (start+j)).maxDiameter := Nat.floor_le (mul_nonneg hδ.le (hnonneg j))
  refine ⟨{
    start := start,ready := le_max_left _ _,delta := δ,delta_pos := hδ,
    time_nonneg := hnonneg,depthPositive := ?_,minimumBudget := ?_,energyGate := ?_ }⟩
  · intro j
    have htj : 2/δ≤ SuppliedScale.time ell (B.mesh (start+j)).maxDiameter :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (ht j)
    have hh := (div_le_iff₀ hδ).mp htj
    have hf := Nat.lt_floor_add_one (δ*SuppliedScale.time ell (B.mesh (start+j)).maxDiameter)
    have hn : (1 : ℝ)≤⌊δ*SuppliedScale.time ell (B.mesh (start+j)).maxDiameter⌋₊ := by nlinarith
    exact_mod_cast hn
  · intro j
    apply host_budget _ hell
      (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh _)).2 hΛ hα ha hρ
    have hcost : hostCost ell Λ α a ν≤(v/2)*SuppliedScale.time ell (B.mesh (start+j)).maxDiameter := by
      have htj : 2*hostCost ell Λ α a ν/v≤ SuppliedScale.time ell (B.mesh (start+j)).maxDiameter :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans (ht j)
      nlinarith [(div_le_iff₀ hv).mp htj]
    have hf := mul_le_mul_of_nonneg_left (hfloor j) hb.le
    have hg := mul_le_mul_of_nonneg_right hδb (hnonneg j)
    dsimp only [v,b] at *
    nlinarith
  · intro j
    apply (le_div_iff₀ log_two_pos).mpr
    have hf := mul_le_mul_of_nonneg_left (hfloor j) he.le
    have hg := mul_le_mul_of_nonneg_right hδe (hnonneg j)
    dsimp only [e,SuppliedScale.time] at *
    nlinarith

/-- The exact floor loses at most one depth and is cofinal on the
original tail. No bound in the enumeration label is asserted. -/
theorem floor_depth_tendsto (hd : 2≤ d) (B : SuppliedMappedFamily Ω)
    {ell δ : ℝ} (hell : 0<ell) (hδ : 0<δ) (start : ℕ) :
    Tendsto (fun j => ⌊δ*SuppliedScale.time ell (B.mesh (start+j)).maxDiameter⌋₊) atTop atTop := by
  have hs : Tendsto (fun j : ℕ => start+j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_left _ _) tendsto_id
  exact tendsto_nat_floor_atTop.comp
    (((SuppliedScale.time_tendsto hell
      (fun m => (Geometry.FixedChart.diameters_pos (by omega : 0<d) (B.mesh m)).2)
      B.fine).comp hs).const_mul_atTop hδ)

end RitzPk.Completion.Public.SuppliedPower
