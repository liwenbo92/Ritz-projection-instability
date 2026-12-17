import RitzPk.CatalogV9Prepare
import RitzPk.Completion.Public.SuppliedScheduleAsymptotics
/- Retain the dyadic grid and the metric bounds throughout the supplied schedule. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open RitzMain.Analysis.ScaleSelection Geometry.FixedGrid
open scoped Classical ENNReal Distributions Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Source-level M08 producer from the actual original seed. It does not
accept a completion family, physical certificate, or grading conclusion. -/
theorem every_v09
    (S : EnclosedSeed d k) (hd : 2≤ d) (hk : 1≤ k)
    (B : MappedCatalogue Ω) (normalized : B.GloballyNormalized)
    (hne : (Ω:Set (E d)).Nonempty) (ell : ℝ) (hell : 0<ell)
    (sizeBound : ∀ i,(B.realization i).mesh.maxDiameter≤ ell) :
    ∃ C : StructuralConstants d Ω, ∃ K : ℝ, 0 < K ∧ ∀ requested : ℕ→ℕ,
      ∀ Λ ν : ℝ, 0<Λ → 1<ν →
      ∃ X : EveryMemberCompletion B k hd C ell Λ ν requested, ∀ i,
          (X.completion i).finalMesh.MetricBounds K ∧
          (X.completion i).prepared = dyadicMesh (B.realization i)
            (linearLevel X.offset X.slope (X.family.depth i)) := by
  obtain ⟨C,a,b,α,ρ,β,ha,hb,hα,hα1,hρ,hρ1,hβ,K,hK,tests,hproduce⟩ :=
    prepared_v09 S hk hd B normalized hne ell hell sizeBound
  refine ⟨C,K,hK,?_⟩
  intro requested Λ ν hΛ hν
  obtain ⟨q,hrequested,A,hA,hprepared⟩ := hproduce requested
  let τ : ℝ := ρ/Real.exp 1
  have hτ : 0<τ := div_pos hρ (Real.exp_pos 1)
  have hτ1 : τ<1 := (div_lt_one (Real.exp_pos 1)).mpr
    (hρ1.trans (Real.one_lt_exp_iff.mpr zero_lt_one))
  obtain ⟨start,hstart,hsmall⟩ := exists_admissible_start b 0
  obtain ⟨offset,slope,hoffset,hslope,hselected,henergy⟩ :=
    linearLevel_exists (a:=α*ell) (b:=b*ell) (ρ:=τ) (B:=β)
      (mul_pos hα hell) (mul_pos hb hell) hτ hτ1 (zero_lt_one.trans hβ).le hΛ hν start
  have hslope1 : 1≤ slope := by omega
  let depth : ℕ→ℕ := fun i => enumerationDepth ell (B.realization i).mesh.minDiameter (q i) i
  let level : ℕ→ℕ := fun i => linearLevel offset slope (depth i)
  have hdepth : Tendsto depth atTop atTop := enumeration_depth_cofinal ell _ q
  have hdepthPos (i : ℕ) : 1≤ depth i :=
    (by omega : 1≤ i+1).trans (enumerationDepth_label ell _ _ i)
  have hready (i : ℕ) : q i≤ level i := enumeration_level_ready ell _ (q i) i offset slope hslope1
  have hdepthLevel (i : ℕ) : depth i≤ level i := depth_le_linearLevel offset slope _ hslope1
  let P (i : ℕ) := Classical.choose (hprepared i (level i) (depth i) (hready i))
  have hK' (i : ℕ) : (P i).completion.finalMesh.MetricBounds K := Classical.choose_spec (hprepared i (level i) (depth i) (hready i))
  let F : ScheduledFamily Ω k hd C := preparedScheduledFamily hd C B id level depth
    hdepth hdepthPos hdepthLevel a b α ρ β ell hb hell sizeBound P
      (fun i => henergy (depth i))
  have hmin (i : ℕ) : (α*ell)*dyadic (level i)*τ^(depth i)≤
      (P i).completion.finalMesh.minDiameter :=
    preparedSource_enumeration_minimum hd C (B.realization i) ell hell (q i) i (level i)
      a b α ρ β hα hρ (P i)
  have hmax (i : ℕ) : (P i).completion.finalMesh.maxDiameter≤(b*ell)*dyadic (level i) := by
    have hh := (preparedSource_maximum hd C _ _ _ k a b α ρ β (P i)).trans
      (mul_le_mul_of_nonneg_left (sizeBound i) (mul_pos hb (dyadic_pos _)).le)
    exact hh.trans_eq (by ring)
  have hμsmall (i : ℕ) : (P i).completion.finalMesh.minDiameter≤ ell := by
    have hlev : start≤ level i := hoffset.trans (Nat.le_add_right _ _)
    have hsmall' : b*dyadic (level i)≤1 :=
      ((mul_le_mul_of_nonneg_left (dyadic_le_of_le hlev) hb.le).trans hsmall).trans (by norm_num)
    have hu := (P i).completion.finalMesh.minDiameter_le_maxDiameter.trans (hmax i)
    exact hu.trans (by
      have hh := mul_le_mul_of_nonneg_right hsmall' hell.le
      convert hh using 1 <;> ring)
  obtain ⟨L,hL,hlogBound⟩ := exists_linear_actual_log_bound hα hα1 hτ hτ1 offset slope
  have hlog (i : ℕ) : F.logSize ell i≤ L*(1+(F.depth i : ℝ)) :=
    hlogBound (depth i) ell _ hell (hμsmall i) (hmin i)
  have hgrade (i : ℕ) : Λ*((F.stage i).maximum)^ν≤(F.stage i).minimum :=
    grading_of_later_selected_scale (mul_pos hα hell) (mul_pos hb hell) hτ hΛ hν
      start (level i) (depth i) (hselected (depth i))
      (P i).completion.finalMesh.minDiameter_le_maxDiameter (hmin i) (hmax i)
  have happ : F.Approximation := by
    intro u ε hε
    filter_upwards [preparedSource_allLater_approximation hd C B tests q A hA id level depth
      tendsto_id hready a b α ρ β P u ε hε] with i hi
    obtain ⟨v,hv⟩ := hi
    exact ⟨⟨v.val,mapped_mem_ambientSpace_self _ k v⟩,hv⟩
  have hlogs : F.AllLogPowers ell := log_powers_of_linear_depth hdepth hL C.signal_pos
    C.growth_gt_one (fun i => logScale_ge_one ell _) hlog (fun i => (P i).growth)
  refine ⟨{
    family := F
    tests := tests
    obligation := q
    requested_le := hrequested
    refinementTests := A
    offset := offset
    slope := slope
    slope_pos := hslope1
    refLower := a
    refUpper := b
    refLower_pos := ha
    refUpper_pos := hb
    depth_formula := fun _ => rfl
    completion := fun i => (P i).completion
    prepared_eq := fun i => (P i).prepared_eq.trans (hA i (level i)).symm
    stage_eq := fun _ => rfl
    grading := hgrade
    finiteTests := fun i j hj => preparedSource_finite_tests hd C B tests q A hA
      i (level i) (depth i) (hready i) a b α ρ β (P i) j hj
    approximation := happ
    logConstant := L
    logConstant_pos := hL
    log_actual_depth := hlog
    powerConstant := C.signal
    exponent := Real.log C.growth/(2*L)
    powerConstant_pos := C.signal_pos
    exponent_pos := div_pos (Real.log_pos C.growth_gt_one) (by positivity)
    power := ?_
    allLogPowers := hlogs },fun j => ⟨hK' j,(P j).prepared_eq⟩⟩
  intro i
  exact actual_power_from_linear_log hell (F.minimumPositive i) C.signal_pos
    C.growth_gt_one hL (hdepthPos i) (hlog i) (P i).growth

end RitzPk.Completion.Public.SuppliedFamily
