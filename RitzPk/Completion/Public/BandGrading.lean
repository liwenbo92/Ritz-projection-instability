import RitzPk.Completion.Public.SuppliedPolynomialClock
import RitzPk.Completion.Inputs.CatalogueRetainedRows

/-! The scalar estimates use a floor only as a comparison bound.
No stage, source or originally enumerated depth is replaced. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.SuppliedLocalized
open RitzMain.Analysis.Sobolev (E)
open Filter Set AvailableScales SuppliedPower RitzMain.Analysis.ScaleSelection
open RitzPk.Completion.Inputs
open scoped Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def bandIndex (shift row N J : ℕ) := shift + siblingLevel row (2*J+N)

structure BandClock (B : SuppliedMappedFamily Ω) (ell Λ ν α ρ β : ℝ)
    (onset shift row N : ℕ) where
  ready : ∀ J, onset ≤ bandIndex shift row N J
  time_nonneg : ∀ J, 0 ≤ log₂ (ell/(B.mesh (bandIndex shift row N J)).maxDiameter)
  minimumBudget : ∀ J, Λ*((B.mesh (bandIndex shift row N J)).maxDiameter)^ν ≤
    α*(B.mesh (bandIndex shift row N J)).minDiameter*ρ^(2*J+N+1)
  energyGate : ∀ J, (max (log₂ β) 0+2)*((2*J+N+1 : ℕ) : ℝ) ≤
    log₂ (ell/(B.mesh (bandIndex shift row N J)).maxDiameter)
  linearConstant : ℝ
  linearConstant_pos : 0 < linearConstant
  linearTime : ∀ J, log₂ (ell/(B.mesh (bandIndex shift row N J)).maxDiameter) ≤
    linearConstant*(1+(J : ℝ))

/-- Any smaller depth is paid by the same floor-clock inequalities. -/
theorem floor_budget_at (hd : 2 ≤ d) (B : SuppliedMappedFamily Ω)
    {ell Λ ν p α a ρ β : ℝ} {onset : ℕ}
    (W : FloorClock B ell Λ ν p α a ρ β onset)
    (hα : 0 < α) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (m n : ℕ) (hm : W.start ≤ m)
    (hmin : a*ell*((B.mesh m).maxDiameter/ell)^p ≤ (B.mesh m).minDiameter)
    (hn : (n : ℝ) ≤ W.delta*SuppliedScale.time ell (B.mesh m).maxDiameter) :
    0 ≤ log₂ (ell/(B.mesh m).maxDiameter) ∧
    Λ*((B.mesh m).maxDiameter)^ν ≤ α*(B.mesh m).minDiameter*ρ^n ∧
    (max (log₂ β) 0+2)*(n : ℝ) ≤ log₂ (ell/(B.mesh m).maxDiameter) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  have hfloor := Nat.le_floor hn
  refine ⟨div_nonneg (W.time_nonneg j) log_two_pos.le, (W.minimumBudget j).trans ?_, ?_⟩
  · have hμ := (Geometry.FixedChart.diameters_pos (by omega : 0 < d)
      (B.mesh (W.start+j))).1
    have hpow := pow_le_pow_of_le_one hρ.le hρ1.le hfloor
    have hbase := mul_le_mul_of_nonneg_left hmin hα.le
    simp only [← mul_assoc] at hbase
    exact mul_le_mul hbase hpow (pow_pos hρ _).le (mul_pos hα hμ).le
  · apply le_trans _ (W.energyGate j)
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hfloor)
      (by linarith [le_max_right (log₂ β) 0])

/-- The retained offset and slope are charged to one linear time bound. -/
theorem band_time_upper (hd : 2 ≤ d) (B : SuppliedMappedFamily Ω)
    {ell : ℝ} (hell : 0 < ell) (D : DyadicSupply B ell) (shift row N : ℕ)
    (hready : ∀ J, D.start ≤ bandIndex shift row N J) :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℕ,
      log₂ (ell/(B.mesh (bandIndex shift row N J)).maxDiameter) ≤ C*(1+(J : ℝ)) := by
  let b := shift + 2^(row+1)*(2*N+1)
  let l := 2^(row+1)*4
  have heq (J : ℕ) : bandIndex shift row N J = linearLevel b l J := by
    unfold bandIndex siblingLevel linearLevel
    dsimp only [b,l]
    ring
  let C : ℝ := 1+|(b : ℝ)-log₂ D.lower|+(l : ℝ)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro J
  have ht := (dyadic_time_bounds hd B hell D _ (hready J)).2
  have hdiv := div_le_div_of_nonneg_right ht log_two_pos.le
  have hid : ((bandIndex shift row N J : ℕ) : ℝ)*Real.log 2/Real.log 2-
      Real.log D.lower/Real.log 2=(b : ℝ)-log₂ D.lower+(l : ℝ)*(J : ℝ) := by
    rw [heq]
    simp only [linearLevel,Nat.cast_add,Nat.cast_mul,log₂]
    field_simp [log_two_pos.ne']
    ring
  rw [sub_div,hid] at hdiv
  apply hdiv.trans
  have h0 := le_abs_self ((b : ℝ)-log₂ D.lower)
  have h1 := mul_nonneg (abs_nonneg ((b : ℝ)-log₂ D.lower)) ((Nat.cast_nonneg J : (0:ℝ) ≤ J))
  dsimp only [C]
  nlinarith [(Nat.cast_nonneg l : (0:ℝ) ≤ l),(Nat.cast_nonneg J : (0:ℝ) ≤ J)]

theorem bandClock_exists (hd : 2 ≤ d) (B : SuppliedMappedFamily Ω)
    (ell Λ ν α ρ β : ℝ) (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν)
    (hα : 0 < α) (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (D : DyadicSupply B ell) (subpower : B.Subpower)
    (onset shift : ℕ) (cut : ℕ → ℕ) (s M : ℕ) (start : ℕ → ℕ) :
    ∃ t N : ℕ, M ≤ retainedRow cut s t ∧ start t ≤ N ∧
      Nonempty (BandClock B ell Λ ν α ρ β onset shift (retainedRow cut s t) N) := by
  let p : ℝ := (1+ν)/2
  have hp : 1 < p := by dsimp only [p]; linarith
  have hgap : p < ν := by dsimp only [p]; linarith
  obtain ⟨a,ha,hold⟩ := subpower p hp
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hold
  let a₀ := a*ell^(p-1)
  have ha₀ : 0 < a₀ := mul_pos ha (Real.rpow_pos_of_pos hell _)
  obtain ⟨W⟩ := floor_clock_exists hd B ell Λ ν p α a₀ ρ β hell hΛ
    hgap hα ha₀ hρ hρ1 (max onset (max D.start m₀))
  obtain ⟨k,hk⟩ := exists_nat_gt ((1+W.delta*|Real.log D.upper|)/(W.delta*Real.log 2))
  obtain ⟨t,ht⟩ := retainedRow_unbounded cut s (max M k)
  let r := retainedRow cut s t
  let N := max (start t) W.start
  have hkpow : k ≤ 2^(r+1) := by
    have hr : k ≤ r := (le_max_right _ _).trans ht
    have hpow (u : ℕ) : u < 2^(u+1) := by
      induction u with
      | zero => norm_num
      | succ u ih => rw [pow_succ]; omega
    exact hr.trans (hpow r).le
  have hk' : (k : ℝ) ≤ ((2^(r+1) : ℕ) : ℝ) := by exact_mod_cast hkpow
  have hprod := mul_pos W.delta_pos log_two_pos
  have hslope := ((div_le_iff₀ hprod).mp hk.le).trans
    (mul_le_mul_of_nonneg_right hk' hprod.le)
  let m := bandIndex shift r N
  have hsize (J : ℕ) : 2^(r+1)*(2*J+N+1) ≤ m J :=
    (siblingLevel_bounds r (2*J+N)).1.trans (Nat.le_add_left _ _)
  have hstart (J : ℕ) : W.start ≤ m J := by
    have hw : W.start ≤ N := le_max_right _ _
    have hu : 1 ≤ 2^(r+1) := Nat.succ_le_of_lt (by positivity)
    have hh := Nat.mul_le_mul_right (2*J+N+1) hu
    rw [one_mul] at hh
    exact (show W.start ≤ 2*J+N+1 by omega).trans (hh.trans (hsize J))
  have hready (J : ℕ) := W.ready.trans (hstart J)
  have hD (J : ℕ) : D.start ≤ m J :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hready J)
  have hmin (J : ℕ) : a₀*ell*((B.mesh (m J)).maxDiameter/ell)^p ≤
      (B.mesh (m J)).minDiameter := by
    have hH := (Geometry.FixedChart.diameters_pos (by omega : 0 < d) (B.mesh (m J))).2
    have h := hm₀ (m J) (((le_max_right _ _).trans (le_max_right _ _)).trans (hready J))
    simpa only [a₀,SuppliedPolynomial.normalized_power_identity hell hH] using h
  have hdepth (J : ℕ) : ((2*J+N+1 : ℕ) : ℝ) ≤
      W.delta*SuppliedScale.time ell (B.mesh (m J)).maxDiameter := by
    let n := 2*J+N+1
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by unfold n; omega)
    have h1 := mul_le_mul_of_nonneg_right hslope ((Nat.cast_nonneg n : (0:ℝ) ≤ n))
    have h2 : ((2^(r+1) : ℕ) : ℝ)*(n : ℝ) ≤ (m J : ℝ) := by exact_mod_cast hsize J
    have h3 := mul_le_mul_of_nonneg_right h2 hprod.le
    have h4 := mul_le_mul_of_nonneg_left hn (mul_nonneg W.delta_pos.le (abs_nonneg (Real.log D.upper)))
    have h5 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log D.upper)) W.delta_pos.le
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (dyadic_time_bounds hd B hell D _ (hD J)).1 W.delta_pos.le)
    change (n : ℝ) ≤ _
    linarith only [h1,h3,h4,h5]
  have hall (J : ℕ) := floor_budget_at hd B W hα hρ hρ1 (m J) (2*J+N+1)
    (hstart J) (hmin J) (hdepth J)
  obtain ⟨C,hC,hupper⟩ := band_time_upper hd B hell D shift r N hD
  refine ⟨t,N,(le_max_left _ _).trans ht,le_max_left _ _,?_⟩
  exact ⟨{ ready := fun J => (le_max_left _ _).trans (hready J)
           time_nonneg := fun J => (hall J).1
           minimumBudget := fun J => (hall J).2.1
           energyGate := fun J => (hall J).2.2
           linearConstant := C
           linearConstant_pos := hC
           linearTime := hupper }⟩

end RitzPk.Completion.Public.SuppliedLocalized
