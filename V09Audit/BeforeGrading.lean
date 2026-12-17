import RitzPk.CatalogV9Power
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open RitzMain.Analysis.ScaleSelection Geometry.FixedGrid
open scoped Classical ENNReal Distributions Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def Margin {hd : 2 ≤ d} {C : StructuralConstants d Ω} (F : ScheduledFamily Ω k hd C) : Prop :=
  ∀ ν : ℝ, 1 < ν → ∃ c : ℝ, 0 < c ∧
    let f := fun i => (ν-1)*(F.depth i : ℝ)*Real.log (F.depth i+2 : ℝ)-c*(1+F.depth i)
    Tendsto f atTop atTop ∧ ∀ i, f i ≤
      Real.log ((F.stage i).minimum / (F.stage i).maximum ^ ν)

private theorem margin_bound {a b τ E : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < τ) (hE : 1 ≤ E) (offset : ℕ)
    {hd : 2 ≤ d} {C : StructuralConstants d Ω} (F : ScheduledFamily Ω k hd C)
    (hf : Tendsto F.depth atTop atTop)
    (hm : ∀ i, let m := gradingIndependentLevel offset E (F.depth i)
               a * dyadic m * τ^(F.depth i) ≤ (F.stage i).minimum ∧
               (F.stage i).minimum ≤ (F.stage i).maximum ∧
               (F.stage i).maximum ≤ b * dyadic m) : Margin F := by
  intro ν hν
  let c := |Real.log a - ν * Real.log b| + |Real.log τ| + 1
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_,?_⟩
  · have hn : Tendsto (fun i => (F.depth i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hf
    have hn2 : Tendsto (fun i => (F.depth i : ℝ)+2) atTop atTop :=
      tendsto_atTop_mono (fun i => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)) hn
    have hl := Real.tendsto_log_atTop.comp hn2
    apply tendsto_atTop_mono' _ _ hn
    filter_upwards [hl.eventually (eventually_ge_atTop ((2*c+1)/(ν-1)))] with i hi
    have hz := (div_le_iff₀ (by linarith : 0 < ν-1)).mp hi
    have hp : (1:ℝ) ≤ F.depth i := by exact_mod_cast F.depthPositive i
    change 2*c+1 ≤ Real.log (F.depth i+2 : ℝ)*(ν-1) at hz
    nlinarith [mul_le_mul_of_nonneg_right hz (by linarith : (0:ℝ) ≤ F.depth i)]
  · intro i
    let n := F.depth i
    let m := gradingIndependentLevel offset E n
    obtain ⟨hmin,hmm,hmax⟩ := hm i
    have hμ := F.minimumPositive i
    have hH := hμ.trans_le hmm
    have hl := Real.log_le_log (show 0 < a*dyadic m*τ^n by unfold dyadic; positivity) hmin
    have hu := Real.log_le_log hH hmax
    have hm0 : 0 < dyadic m := dyadic_pos _
    have he : Real.log (dyadic m) = -(m : ℝ)*Real.log 2 := by
      rw [dyadic,Real.log_pow,Real.log_div one_ne_zero (by norm_num),Real.log_one]; ring
    change Real.log (F.stage i).maximum ≤ Real.log (b*dyadic m) at hu
    rw [Real.log_mul (mul_pos ha hm0).ne' (pow_pos ht n).ne',Real.log_mul ha.ne' hm0.ne',
      he,Real.log_pow] at hl
    rw [Real.log_mul hb.ne' hm0.ne',he] at hu
    have h2 := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hceil : (n:ℝ)*(E+Real.log (n+2:ℝ)/Real.log 2) ≤ (m:ℝ) :=
      (Nat.le_ceil _).trans (by unfold m gradingIndependentLevel; push_cast; linarith)
    have hs : (n:ℝ)*Real.log (n+2:ℝ) ≤ (m:ℝ)*Real.log 2 := by
      have hx := mul_le_mul_of_nonneg_right hceil h2.le
      rw [mul_assoc,add_mul,div_mul_cancel₀ _ h2.ne'] at hx
      exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (mul_nonneg (zero_le_one.trans hE) h2.le)) (Nat.cast_nonneg n)) hx
    have hc1 : -c ≤ Real.log a - ν * Real.log b := by
      unfold c; linarith [neg_abs_le (Real.log a - ν * Real.log b),abs_nonneg (Real.log τ)]
    have hc2 : -c ≤ Real.log τ := by
      unfold c; linarith [neg_abs_le (Real.log τ),abs_nonneg (Real.log a - ν * Real.log b)]
    change (ν-1)*(n:ℝ)*Real.log (n+2:ℝ)-c*(1+n) ≤ _
    rw [Real.log_div hμ.ne' (Real.rpow_pos_of_pos hH ν).ne',Real.log_rpow hH]
    linarith only [hl,mul_le_mul_of_nonneg_left hu (by linarith : 0 ≤ ν),
      mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ ν-1),hc1,
      mul_le_mul_of_nonneg_left hc2 (Nat.cast_nonneg (α := ℝ) n)]

/-- The schedule is fixed before any grading pair is specified. -/
theorem before_grading
    (S : EnclosedSeed d k) (hd : 2≤ d) (hk : 1≤ k)
    (B : MappedCatalogue Ω) (normalized : B.GloballyNormalized)
    (hne : (Ω:Set (E d)).Nonempty) (ell : ℝ) (hell : 0<ell)
    (sizeBound : ∀ i,(B.realization i).mesh.maxDiameter≤ ell) :
    ∃ C : StructuralConstants d Ω, ∃ K : ℝ, 0 < K ∧ ∀ req : ℕ → ℕ,
      ∃ X : GradingIndependentCompletion B k hd C ell, Margin X.family ∧ ∀ i,
        req i ≤ X.level i ∧ (X.completion i).finalMesh.MetricBounds K ∧
        (X.completion i).prepared = dyadicMesh (B.realization i) (X.level i) := by
  obtain ⟨C,a,b,α,ρ,β,ha,hb,hα,hα1,hρ,hρ1,hβ,K,hK,tests,hproduce⟩ :=
    prepared_v09 S hk hd B normalized hne ell hell sizeBound
  refine ⟨C,K,hK,?_⟩
  intro req
  obtain ⟨q,hrequested,A,hA,hprepared⟩ := hproduce req
  let τ : ℝ := ρ/Real.exp 1
  have hτ : 0<τ := div_pos hρ (Real.exp_pos 1)
  have hτ1 : τ<1 := (div_lt_one (Real.exp_pos 1)).mpr
    (hρ1.trans (Real.one_lt_exp_iff.mpr zero_lt_one))
  obtain ⟨start,hstart,hsmall⟩ := exists_admissible_start b 0
  obtain ⟨offset,E,hoffset,hE,henergy,hselected⟩ :=
    gradingIndependent_energy_clock_exists β (zero_lt_one.trans hβ).le start
  let depth : ℕ→ℕ := fun i => enumerationDepth ell (B.realization i).mesh.minDiameter (q i) i
  let level : ℕ→ℕ := fun i => gradingIndependentLevel offset E (depth i)
  have hdepth : Tendsto depth atTop atTop := enumeration_depth_cofinal ell _ q
  have hdepthPos (i : ℕ) : 1≤ depth i :=
    (by omega : 1≤ i+1).trans (enumerationDepth_label ell _ _ i)
  have hready (i : ℕ) : q i≤ level i := gradingIndependent_level_ready ell _ (q i) i offset E hE
  have hdepthLevel (i : ℕ) : depth i≤ level i := depth_le_gradingIndependentLevel offset E hE _
  let P (i : ℕ) := Classical.choose (hprepared i (level i) (depth i) (hready i))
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
  obtain ⟨K,hK,hlogBound⟩ := exists_nearlog_actual_log_bound hα hα1 hτ hτ1 offset E hE
  have hlog (i : ℕ) : F.logSize ell i≤ K*(F.depth i : ℝ)*Real.log (F.depth i+2 : ℝ) :=
    hlogBound (depth i) (hdepthPos i) ell _ hell (hμsmall i) (hmin i)
  have happ : F.Approximation := by
    intro u ε hε
    filter_upwards [preparedSource_allLater_approximation hd C B tests q A hA id level depth
      tendsto_id hready a b α ρ β P u ε hε] with i hi
    obtain ⟨v,hv⟩ := hi
    exact ⟨⟨v.val,mapped_mem_ambientSpace_self _ k v⟩,hv⟩
  have hlogs : F.AllLogPowers ell := log_powers_of_nearlog_depth hdepth hK C.signal_pos
    C.growth_gt_one (fun i => logScale_ge_one ell _) hlog (fun i => (P i).growth)
  have hgrade : F.EveryGrading := by
    intro Λ ν hΛ hν
    filter_upwards [hdepth.eventually
      (hselected (α*ell) (b*ell) τ Λ ν hτ hτ1 hν start)] with i hi
    exact grading_of_later_selected_scale (mul_pos hα hell) (mul_pos hb hell) hτ hΛ hν
      start (level i) (depth i) hi
      (P i).completion.finalMesh.minDiameter_le_maxDiameter (hmin i) (hmax i)
  refine ⟨{
    family := F
    tests := tests
    obligation := q
    refinementTests := A
    depth_formula := fun _ => rfl
    refLower := a
    refUpper := b
    refLower_pos := ha
    refUpper_pos := hb
    offset := offset
    energySlope := E
    energySlope_ge_one := hE
    level := level
    level_formula := fun _ => rfl
    completion := fun i => (P i).completion
    prepared_eq := fun i => (P i).prepared_eq.trans (hA i (level i)).symm
    stage_eq := fun _ => rfl
    depth_ge_label := fun i => enumerationDepth_label ell _ _ i
    everyGrading := hgrade
    approximation := happ
    allLogPowers := hlogs
    logConstant := K
    logConstant_pos := hK
    log_actual_depth := hlog
    lowerConstant := C.signal
    lowerExponent := Real.log C.growth/max K (1/Real.log 3)
    lowerConstant_pos := C.signal_pos
    lowerExponent_pos := div_pos (Real.log_pos C.growth_gt_one)
      (hK.trans_le (le_max_left _ _))
    logarithmicGrowth := ?_ }, margin_bound (mul_pos hα hell) (mul_pos hb hell) hτ hE offset F hdepth
      (fun i => ⟨hmin i,(P i).completion.finalMesh.minDiameter_le_maxDiameter,hmax i⟩), fun i => ⟨(hrequested i).trans (hready i),
      Classical.choose_spec (hprepared i (level i) (depth i) (hready i)), (P i).prepared_eq⟩⟩
  exact Eventually.of_forall (fun i => actual_nearlog_growth (hdepthPos i)
    (logScale_ge_one ell _) hK C.signal_pos C.growth_gt_one (hlog i) (P i).growth)

end RitzPk.Completion.Public.SuppliedFamily


namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory PositiveTests Geometry.FixedGrid
open scoped Classical ENNReal Topology Distributions
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The alternative after D.4. One positive family works eventually for each grading. -/
theorem D4_before_grading (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (B : MappedCatalogue Ω) (normalized : B.GloballyNormalized)
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ (ell : ℝ) (C : StructuralConstants d Ω) (K : ℝ), 0 < ell ∧ 0 < K ∧
    ∀ req : ℕ → ℕ, ∃ X : GradingIndependentCompletion B k hd C ell,
      X.family.Positive ∧ SuppliedFamily.Margin X.family ∧ X.family.H01Converges ∧ ∀ i,
        req i ≤ X.level i ∧ (X.completion i).finalMesh.MetricBounds K ∧
        (X.completion i).prepared = dyadicMesh (B.realization i) (X.level i) ∧
        (∀ p, ((B.realization i).mesh.pkStage p).V ≤ ((X.completion i).finalMesh.pkStage p).V) ∧
        (3 ≤ d → ‖H01_gradient (X.family.stage i).trial.D
          (H01_test _ (X.family.source i))‖ ≤ C.sourceEnergy*(1/2 : ℝ)^(i+1)) := by
  obtain ⟨ell,hell,hsize⟩ := catalogue_size_v09 B
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  obtain ⟨C,K,hK,h⟩ := SuppliedFamily.before_grading S hd hk B normalized hne ell hell hsize
  obtain ⟨A⟩ := buffer_exists C
  refine ⟨ell,A.constants,K,hell,hK,?_⟩
  intro req
  obtain ⟨X,hmargin,hX⟩ := h req
  obtain ⟨P⟩ := A.scheduled X.family (fun j => by
    rw [X.stage_eq j]
    exact A.constants.inside)
  refine ⟨{
    family := P.family
    tests := X.tests
    obligation := X.obligation
    refinementTests := X.refinementTests
    depth_formula := X.depth_formula
    refLower := X.refLower
    refUpper := X.refUpper
    refLower_pos := X.refLower_pos
    refUpper_pos := X.refUpper_pos
    offset := X.offset
    energySlope := X.energySlope
    energySlope_ge_one := X.energySlope_ge_one
    level := X.level
    level_formula := X.level_formula
    completion := X.completion
    prepared_eq := X.prepared_eq
    stage_eq := X.stage_eq
    depth_ge_label := X.depth_ge_label
    everyGrading := X.everyGrading
    approximation := X.approximation
    allLogPowers := P.allLogPowers X.allLogPowers
    logConstant := X.logConstant
    logConstant_pos := X.logConstant_pos
    log_actual_depth := X.log_actual_depth
    lowerConstant := X.lowerConstant / 5
    lowerExponent := X.lowerExponent
    lowerConstant_pos := div_pos X.lowerConstant_pos (by norm_num)
    lowerExponent_pos := X.lowerExponent_pos
    logarithmicGrowth := ?_ }, P.positive,hmargin,
    P.family.H01Converges_of_approximation (B.realization 0).mesh.bounded X.approximation,?_⟩
  · filter_upwards [X.logarithmicGrowth] with j hj
    exact P.lower hj
  · intro i
    refine ⟨(hX i).1,(hX i).2.1,(hX i).2.2,(X.completion i).original_space_le,?_⟩
    intro hd3
    exact (P.family.energy hd3 i).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (X.depth_ge_label i))
      A.constants.sourceEnergy_nonneg)

end RitzPk.Completion.Public
