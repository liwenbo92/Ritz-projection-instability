import RitzPk.PreselectV9Grid
import RitzPk.RadialHostV5Main
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.V09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry Set MeasureTheory Filter Metric
open NodalImage AvailableScales
open scoped Classical ENNReal Distributions Topology NNReal
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {hd : 2 ≤ n+1} {P : BoundaryPresentation Ω q} {J : P.MixedJoins q}
  {ω : ℝ → ℝ}

theorem starts (K : UniversalPolynomialClock q ω 1) (start gap : ℕ) :
    ∃ t : ℕ, ∀ i : ℕ, ∃ W : Levels q (polynomialInterpolationError q ω) start gap,
      W.m 0 = t+i ∧ W.r 0 = K.level (t+i) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (K.eventual_affine_upper zero_lt_one)
  refine ⟨start+T+gap,fun i => ?_⟩
  let N := start+T+i
  let M := gap
  have hM : gap ≤ M := le_rfl
  have hN : start+T ≤ N := Nat.le_add_right _ _
  let m := coarse N M
  have hm (i) : N ≤ m i := Nat.le_add_right _ _
  have hi (i) : m (i+1) = m i + M := coarse_gap N M i
  let W : Levels q (polynomialInterpolationError q ω) start gap := {
    m := m
    r := K.level ∘ m
    ready := (show start ≤ N by omega).trans (hm 0)
    before := fun i => K.finer _
    step := fun i => (Nat.add_le_add (le_refl (m i)) hM).trans (hi i).symm.le
    dominates := by
      intro i
      have hg := hi i
      have hle : m i ≤ m (i+1) := by omega
      have h1 := K.level_add_le (m i) (m (i+1)) hle
      change m (i+1) + K.level (m i) ≤ m i + K.level (m (i+1))
      omega
    linear := affine_bound (f := K.level ∘ m) (N := N) (M := M) (c := 1+1) (by norm_num)
      (fun i => hT _ ((show T ≤ N by omega).trans (hm i)))
    interpolation := by
      intro i
      change polynomialInterpolationError q ω (dyadic (K.level (m i))) ≤ dyadic (m i)^q
      simpa only [unit_scale] using K.errorBudget (m i) }

  have hz : m 0 = start+T+gap+i := by unfold m coarse N M; omega
  exact ⟨W,hz,congrArg K.level hz⟩

theorem finer_power (K : UniversalPolynomialClock q ω 1) (p : ℝ) (hp : 1 < p) :
    ∀ᶠ m in atTop, dyadic m ^ p ≤ dyadic (K.level m) := by
  have he : 0 < (p-1)/2 := by linarith
  filter_upwards [K.eventual_affine_upper he,eventually_ge_atTop 1] with m hm h1
  have h : (K.level m : ℝ) ≤ p*(m:ℝ) := by
    have hε := le_mul_of_one_le_right he.le (show (1:ℝ) ≤ m by exact_mod_cast h1)
    linarith
  have hh : log₂ (1*1^p/1)+(K.level m:ℝ) ≤ p*(m:ℝ) := by
    simpa [log₂] using h
  simpa using grading_of_bare_exponents (a := 1) (A := 1) zero_lt_one zero_lt_one hh

structure Row (Ω B : TopologicalSpace.Opens (E (n+1))) (q : ℕ) where
  base : ℕ → FixedRealization Ω
  Y : ∀ m, Stage (base m) q
  G : PolynomialGeometryConstants
  presentation : BoundaryPresentation Ω q
  joins : presentation.MixedJoins q
  empty : joins.selected = ∅
  controlled : ∀ i, Controlled joins G B (Y i)
  (κ l u : ℝ)
  positive : 0 < κ ∧ 0 < l ∧ 0 < u
  shape : ∀ i, (Y i).mesh.ShapeBound κ
  sizes : ∀ i, l * dyadic i ≤ (Y i).mesh.maxDiameter ∧
      (Y i).mesh.maxDiameter ≤ u * dyadic i
  lower : ∀ p : ℝ, 1 < p → ∃ a : ℝ, 0 < a ∧ ∀ᶠ m in atTop,
    a * ((Y m).mesh.maxDiameter)^p ≤ (Y m).mesh.minDiameter

theorem preselect {O : FixedRealization Ω} (Z : FirstSupply O B q k ω P J) (hj : J.selected = ∅)
    (K : UniversalPolynomialClock q ω 1) :
    ∃ X : Row Ω B q, X.presentation = P ∧
      ∀ i, ∃ S : PersistentFixed.RawSubdivision O, X.base i = S.realization := by
  obtain ⟨t,h⟩ := starts K Z.first Z.gap
  choose W hw hr using h
  choose R Y hY hS hH hL using fun i => Z.make (W i)
  have eq (i : ℕ) : dyadic ((W i).m 0) = dyadic t * dyadic i := by
    rw [hw,dyadic,dyadic,dyadic,pow_add]
  refine ⟨⟨fun i => (R i).realization,Y,Z.G,P,J,hj,hY,Z.κ,Z.H.coarseLower * dyadic t,Z.H.coarseUpper * dyadic t,
    ⟨Z.hκ,mul_pos Z.H.coarseLower_pos (dyadic_pos _),mul_pos Z.H.coarseUpper_pos (dyadic_pos _)⟩,
    hS,fun i => ?_,?_⟩,rfl,fun i => ⟨R i,rfl⟩⟩
  · simpa only [eq,mul_assoc] using hH i
  intro p hp
  have hu := Z.H.coarseUpper_pos
  have hm := Z.H.minimumPrefactor_pos
  have hc := Z.H.rho_pos
  refine ⟨Z.H.minimumPrefactor * Z.H.rho / Z.H.coarseUpper^p,by positivity,?_⟩
  have ht : Tendsto (fun i => t+i) atTop atTop := tendsto_atTop_mono (fun i => Nat.le_add_left i t) tendsto_id
  filter_upwards [ht.eventually (finer_power K p hp)] with i hi
  have hb := (hH i).2
  rw [hw] at hb
  have hl := hL i
  rw [hr] at hl
  have hn := (FixedChart.diameters_pos (by omega : 0 < n+1) (Y i).mesh).2
  calc
    _ ≤ Z.H.minimumPrefactor * Z.H.rho / Z.H.coarseUpper^p *
        (Z.H.coarseUpper * dyadic (t+i))^p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn.le hb (by linarith)) (by positivity)
    _ = Z.H.minimumPrefactor * Z.H.rho * dyadic (t+i)^p := by
      rw [Real.mul_rpow hu.le (dyadic_pos _).le,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hi (mul_pos hm hc).le).trans hl

end RitzPk.Completion.Public.PolynomialHistory.V09
