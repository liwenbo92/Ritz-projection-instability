import RitzPk.Completion.Public.SuppliedFamilyAssemblyApproximation
import RitzPk.Completion.Geometry.SuppliedFamilyReplacementBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric
open RitzMain.Analysis.ScaleSelection Geometry.FixedGrid
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem depth_le_linearLevel (offset slope n : ℕ) (hslope : 1 ≤ slope) :
    n≤linearLevel offset slope n := by
  have h := Nat.mul_le_mul_right n hslope
  simp only [one_mul] at h
  exact h.trans (Nat.le_add_left _ _)

theorem enumeration_level_ready (ell μ : ℝ) (q i offset slope : ℕ)
    (hslope : 1 ≤ slope) :
    q≤linearLevel offset slope (enumerationDepth ell μ q i) :=
  (enumerationDepth_obligation ell μ q i).trans
    (depth_le_linearLevel offset slope _ hslope)

theorem enumeration_depth_cofinal (ell : ℝ) (μ : ℕ→ℝ) (q : ℕ→ℕ) :
    Tendsto (fun i => enumerationDepth ell (μ i) (q i) i) atTop atTop :=
  tendsto_atTop_mono (fun i => (Nat.le_succ i).trans
    (enumerationDepth_label ell (μ i) (q i) i)) tendsto_id

/-- This inequality holds at every member, including coarse initial
members. It is the extra exp(-n) factor in the nonlinear minimum base. -/
theorem minimum_of_log_bound {ell μ t : ℝ} (hell : 0<ell) (hμ : 0<μ)
    (hlog : Real.log (ell/μ)≤t) : ell*Real.exp (-t)≤μ := by
  have hratio : ell/μ≤Real.exp t := by
    simpa only [Real.exp_log (div_pos hell hμ)] using Real.exp_le_exp.mpr hlog
  have hmul : ell≤μ*Real.exp t := by
    simpa only [mul_comm] using (div_le_iff₀ hμ).mp hratio
  rw [Real.exp_neg,← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos t)).mpr hmul

theorem enumeration_minimum (ell μ : ℝ) (hell : 0<ell) (hμ : 0<μ) (q i : ℕ) :
    ell*Real.exp (-(enumerationDepth ell μ q i : ℝ))≤μ :=
  minimum_of_log_bound hell hμ (enumerationDepth_log ell μ q i)

/-- Requested approximation/localization thresholds and the old minimum
are combined before the finite maximum defining slowIndex is taken. -/
def catalogueObligation (ell : ℝ) (μ : ℕ→ℝ) (requested : ℕ→ℕ) (i : ℕ) : ℕ :=
  max (requested i) ⌈Real.log (ell/μ i)⌉₊

theorem catalogueObligation_requested (ell : ℝ) (μ : ℕ→ℝ) (q : ℕ→ℕ) (i : ℕ) :
    q i≤catalogueObligation ell μ q i := le_max_left _ _

theorem catalogueObligation_log (ell : ℝ) (μ : ℕ→ℝ) (q : ℕ→ℕ) (i : ℕ) :
    Real.log (ell/μ i)≤(catalogueObligation ell μ q i : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (q i) ⌈Real.log (ell/μ i)⌉₊))

theorem selected_level_ready (q : ℕ→ℕ) (offset slope : ℕ)
    (hoffset : cumulativeBarrier q 0≤offset) (hslope : 1 ≤ slope) (J : ℕ) :
    q (slowIndex q J)≤linearLevel offset slope J := by
  have hq := (cumulativeBarrier_obligation q (slowIndex q J)).trans (slowIndex_barrier q J)
  have hJ := Nat.mul_le_mul_right J hslope
  simp only [one_mul] at hJ
  unfold linearLevel
  omega

theorem selected_minimum (ell : ℝ) (hell : 0<ell) (μ : ℕ→ℝ)
    (hμ : ∀ i,0<μ i) (q : ℕ→ℕ) (J : ℕ) :
    ell*Real.exp (-(cumulativeBarrier (catalogueObligation ell μ q) 0 : ℝ))*
      Real.exp (-(J : ℝ))≤μ (slowIndex (catalogueObligation ell μ q) J) := by
  let obligation := catalogueObligation ell μ q
  let i := slowIndex obligation J
  have hlog : Real.log (ell/μ i)≤(J+cumulativeBarrier obligation 0 : ℕ) :=
    (catalogueObligation_log ell μ q i).trans (by exact_mod_cast
      (cumulativeBarrier_obligation obligation i).trans (slowIndex_barrier obligation J))
  have h := minimum_of_log_bound hell (hμ i) hlog
  have he : -((J+cumulativeBarrier obligation 0 : ℕ) : ℝ) =
      -(cumulativeBarrier obligation 0 : ℝ)-(J : ℝ) := by push_cast; ring
  rw [he,Real.exp_sub,Real.exp_neg] at h
  simpa only [Real.exp_neg,div_eq_mul_inv,mul_assoc] using h

/-- Exactly the original M10 level, fixed before any grading request. -/
def gradingIndependentLevel (offset : ℕ) (energySlope : ℝ) (n : ℕ) : ℕ :=
  offset+⌈(n : ℝ)*(energySlope+Real.log (n+2 : ℝ)/Real.log 2)⌉₊

theorem depth_le_gradingIndependentLevel (offset : ℕ) (energySlope : ℝ)
    (henergy : 1≤energySlope) (n : ℕ) : n≤gradingIndependentLevel offset energySlope n := by
  have hlog : 0≤Real.log (n+2 : ℝ) :=
    Real.log_nonneg (by linarith only [show (0:ℝ) ≤ n from Nat.cast_nonneg n])
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hs : 1≤energySlope+Real.log (n+2 : ℝ)/Real.log 2 :=
    henergy.trans (le_add_of_nonneg_right (div_nonneg hlog hlog2.le))
  have hmul : (n : ℝ)≤(n : ℝ)*(energySlope+Real.log (n+2 : ℝ)/Real.log 2) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)
  have hn : n≤⌈(n : ℝ)*(energySlope+Real.log (n+2 : ℝ)/Real.log 2)⌉₊ := by
    exact_mod_cast hmul.trans (Nat.le_ceil _)
  exact hn.trans (Nat.le_add_left _ _)

theorem gradingIndependent_level_ready (ell μ : ℝ) (q i offset : ℕ)
    (energySlope : ℝ) (henergy : 1≤energySlope) :
    q≤gradingIndependentLevel offset energySlope (enumerationDepth ell μ q i) :=
  (enumerationDepth_obligation ell μ q i).trans
    (depth_le_gradingIndependentLevel offset energySlope henergy _)

/-- The same fixed near-log clock eventually pays any affine depth
budget. Its parameters are not selected anew after that budget is given. -/
theorem gradingIndependent_eventually_dominates_linear (offset : ℕ)
    (energySlope intercept slope : ℝ) :
    ∀ᶠ n : ℕ in atTop, intercept+slope*(n : ℝ)≤
      (gradingIndependentLevel offset energySlope n : ℝ) := by
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith)
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := Real.tendsto_log_atTop.comp hn
  filter_upwards [hl.eventually (eventually_ge_atTop
      ((slope+1-energySlope)*Real.log 2)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop intercept)]
    with n hlog hn
  have hratio : slope+1-energySlope≤Real.log (n+2 : ℝ)/Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog
  have hs : slope+1≤energySlope+Real.log (n+2 : ℝ)/Real.log 2 := by linarith
  have hm := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)
  have hc := Nat.le_ceil ((n : ℝ)*(energySlope+Real.log (n+2 : ℝ)/Real.log 2))
  have hoff : 0≤(offset : ℝ) := Nat.cast_nonneg offset
  simp only [gradingIndependentLevel,Nat.cast_add]
  nlinarith

theorem gradingIndependent_selectedScale_eventually
    (offset : ℕ) (energySlope a b ρ Λ ν : ℝ)
    (hρ : 0<ρ) (hρ1 : ρ<1) (hν : 1<ν) (mStar : ℕ) :
    ∀ᶠ n : ℕ in atTop, selectedScale a b ρ Λ ν mStar n≤
      gradingIndependentLevel offset energySlope n := by
  filter_upwards [gradingIndependent_eventually_dominates_linear offset energySlope
    (scaleIntercept a b Λ ν mStar) (scaleSlope ρ ν)] with n hn
  have hs := selectedScale_le_linear (a := a) (b := b) (Λ := Λ) hρ hρ1 hν mStar n
  have hreal : (selectedScale a b ρ Λ ν mStar n : ℝ)≤
      (gradingIndependentLevel offset energySlope n : ℝ) := by
    exact hs.trans (by rw [mul_comm (n : ℝ)]; exact hn)
  exact_mod_cast hreal

/-- The fixed near-log clock also works on the possibly nonmonotone
enumeration depths. Only their actual cofinality is used. -/
theorem gradingIndependent_enumeration_selectedScale_eventually
    (offset : ℕ) (energySlope ell : ℝ) (μ : ℕ→ℝ) (q : ℕ→ℕ)
    (a b ρ Λ ν : ℝ) (hρ : 0<ρ) (hρ1 : ρ<1) (hν : 1<ν) (mStar : ℕ) :
    ∀ᶠ i : ℕ in atTop,
      selectedScale a b ρ Λ ν mStar (enumerationDepth ell (μ i) (q i) i)≤
        gradingIndependentLevel offset energySlope (enumerationDepth ell (μ i) (q i) i) :=
  (enumeration_depth_cofinal ell μ q).eventually
    (gradingIndependent_selectedScale_eventually offset energySlope a b ρ Λ ν
      hρ hρ1 hν mStar)

theorem linearLevel_le_gradingIndependentLevel (offset slope n : ℕ) :
    linearLevel offset slope n≤gradingIndependentLevel offset (slope : ℝ) n := by
  have hlog : 0≤Real.log (n+2 : ℝ)/Real.log 2 := div_nonneg
    (Real.log_nonneg (by linarith only [show (0:ℝ) ≤ n from Nat.cast_nonneg n]))
    (Real.log_pos (by norm_num : (1 : ℝ)<2)).le
  have hm : ((slope*n : ℕ) : ℝ)≤
      (n : ℝ)*((slope : ℝ)+Real.log (n+2 : ℝ)/Real.log 2) := by
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg n) hlog]
  have hn : slope*n≤⌈(n : ℝ)*((slope : ℝ)+Real.log (n+2 : ℝ)/Real.log 2)⌉₊ := by
    exact_mod_cast hm.trans (Nat.le_ceil _)
  exact Nat.add_le_add_left hn offset

/-- A squared-gradient exponential budget is paid at every index by
one clock selected before all later grading parameters. Passing an H10
source-norm base requires its square here; no norm/square conflation is
performed. The actual physical scaling estimate is still separate. -/
theorem gradingIndependent_energy_clock_exists (squaredEnergyBase : ℝ)
    (hbase : 0 ≤ squaredEnergyBase) (start : ℕ) :
    ∃ offset : ℕ, ∃ energySlope : ℝ, start≤offset ∧ 1≤energySlope ∧
      (∀ n, dyadic (gradingIndependentLevel offset energySlope n)*squaredEnergyBase^n≤
        (1/4 : ℝ)^n) ∧
      ∀ a b ρ Λ ν : ℝ, 0<ρ → ρ<1 → 1<ν → ∀ mStar : ℕ,
        ∀ᶠ n : ℕ in atTop, selectedScale a b ρ Λ ν mStar n≤
          gradingIndependentLevel offset energySlope n := by
  obtain ⟨offset,slope,hoffset,hslope,hselected,henergy⟩ :=
    linearLevel_exists (a := 1) (b := 1) (ρ := (1/2 : ℝ))
      (B := squaredEnergyBase) (Λ := 1) (ν := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hbase (by norm_num) (by norm_num) start
  refine ⟨offset,(slope : ℝ),hoffset,by exact_mod_cast (show 1 ≤ slope by omega),?_,?_⟩
  · intro n
    exact (mul_le_mul_of_nonneg_right
      (dyadic_le_of_le (linearLevel_le_gradingIndependentLevel offset slope n))
      (pow_nonneg hbase n)).trans (henergy n)
  · intro a b ρ Λ ν hρ hρ1 hν mStar
    exact gradingIndependent_selectedScale_eventually offset slope a b ρ Λ ν hρ hρ1 hν mStar

/-- Every later physical grid remains fine even when the old catalogue
is not a fine family. This is a bound on the same actual final meshes. -/
theorem completed_maximum_tendsto (hd : 2≤d) (B : MappedCatalogue Ω)
    (index level : ℕ→ℕ) (hlevel : ∀ J,J≤level J)
    (host : ∀ J,Fin (dyadicMesh (B.realization (index J)) (level J)).n)
    (N : ∀ J,BoundaryFittedMesh (Geometry.FixedHost.referenceOpen
      (dyadicMesh (B.realization (index J)) (level J)) (host J)))
    (hboundary : ∀ J, RitzMain.Geometry.Collar.simplexBoundaryComplex
      (Geometry.FixedChart.referenceBasis (dyadicMesh (B.realization (index J)) (level J))
        (host J))≤(N J).complex)
    {b ell : ℝ} (hb : 0≤b) (hell : 0≤ell)
    (hsize : ∀ i,(B.realization i).mesh.maxDiameter≤ell)
    (hupper : ∀ J,(dyadicMesh (B.realization (index J)) (level J)).maxDiameter≤
      b*dyadic (level J)*(B.realization (index J)).mesh.maxDiameter) :
    Tendsto (fun J => (completedMesh hd B index level host N hboundary J).maxDiameter)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun J => (b*ell)*dyadic J) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul (b*ell)
  refine squeeze_zero
    (fun J => (Geometry.FixedChart.diameters_pos (by omega)
      (completedMesh hd B index level host N hboundary J)).2.le)
    (fun J => ?_) hlim
  · calc
      _ ≤ (dyadicMesh (B.realization (index J)) (level J)).maxDiameter :=
        (dyadicReplacement hd (B.realization (index J)) (level J)
          (host J) (N J) (hboundary J)).maximumUpper
      _ ≤ b*dyadic (level J)*(B.realization (index J)).mesh.maxDiameter := hupper J
      _ ≤ b*dyadic (level J)*ell :=
        mul_le_mul_of_nonneg_left (hsize (index J)) (mul_nonneg hb (dyadic_pos _).le)
      _ ≤ (b*ell)*dyadic J := by
        have hh := mul_le_mul_of_nonneg_left (dyadic_le_of_le (hlevel J)) (mul_nonneg hb hell)
        rw [mul_right_comm b]
        exact hh

/-- Retaining the old minimum is compatible with the reference power
budget. It cannot be replaced by the host term alone. -/
theorem reference_power_factor {A L ρ : ℝ} (hA : 0≤A) (hL : 0<L)
    (hρ : 0≤ρ) (hρ1 : ρ≤1) (n : ℕ) :
    min 1 (A/L)*ρ^n ≤ min 1 (A*ρ^n/L) := by
  have hp : 0≤ρ^n := pow_nonneg hρ n
  have hp1 : ρ^n≤1 := pow_le_one₀ hρ hρ1
  apply le_min
  · exact (mul_le_mul_of_nonneg_right (min_le_left 1 (A/L)) hp).trans
      (by simpa only [one_mul] using hp1)
  · exact (mul_le_mul_of_nonneg_right (min_le_right 1 (A/L)) hp).trans_eq
      (div_mul_eq_mul_div _ _ _)

theorem effective_base_power (ρ : ℝ) (n : ℕ) :
    (ρ/Real.exp 1)^n=ρ^n*Real.exp (-(n : ℝ)) := by
  have he : Real.exp (n : ℝ)=(Real.exp 1)^n := by
    have h : Real.exp ((n : ℝ)*1)=(Real.exp 1)^n := Real.exp_nat_mul _ _
    simpa only [mul_one] using h
  rw [div_pow,Real.exp_neg,he,div_eq_mul_inv]

/-- Literal M08/M10 minimum on the actual constructed mixed mesh.
The source depth is exactly enumerationDepth, and the old minimum
contributes exp(-n). The effective nonlinear minimum base is rho/exp(1);
this changes no source-energy base. -/
theorem enumeration_actual_minimum (hd : 2≤d) (R : FixedRealization Ω)
    (r : ℕ) (host : Fin (dyadicMesh R r).n)
    (N : BoundaryFittedMesh (Geometry.FixedHost.referenceOpen (dyadicMesh R r) host))
    (hboundary : RitzMain.Geometry.Collar.simplexBoundaryComplex
      (Geometry.FixedChart.referenceBasis (dyadicMesh R r) host)≤N.complex)
    {a L A ρ ell : ℝ} (ha : 0<a) (hL : 0<L) (hA : 0<A)
    (hρ : 0<ρ) (hρ1 : ρ<1) (hell : 0<ell)
    (hmetric : (dyadicMesh R r).MetricBounds L)
    (hprep : a*dyadic r*R.mesh.minDiameter≤(dyadicMesh R r).minDiameter)
    (q i : ℕ)
    (hreference : A*ρ^(enumerationDepth ell R.mesh.minDiameter q i)≤N.minDiameter) :
    (a*min 1 (A/L))*ell*dyadic r*
      (ρ/Real.exp 1)^(enumerationDepth ell R.mesh.minDiameter q i)≤
        (dyadicReplacement hd R r host N hboundary).mesh.minDiameter := by
  let n := enumerationDepth ell R.mesh.minDiameter q i
  let D := min 1 (A/L)
  have hD : 0≤D := le_min (by norm_num) (div_pos hA hL).le
  have hp : 0≤ρ^n := (pow_pos hρ n).le
  have hfinal := Geometry.SuppliedFamily.replacement_minimum_of_reference_budget
    (Geometry.SuppliedFamily.dyadicRealization (by omega) R r) host N (by omega)
    hmetric (mul_pos hA (pow_pos hρ n)).le hreference
  have hold := enumeration_minimum ell R.mesh.minDiameter hell
    (Geometry.FixedChart.diameters_pos (by omega) R.mesh).1 q i
  have hfactor := reference_power_factor hA.le hL hρ.le hρ1.le n
  calc
    _ = (a*dyadic r*(ell*Real.exp (-(n : ℝ))))*(D*ρ^n) := by
      rw [effective_base_power]
      dsimp only [n,D]
      ring
    _ ≤ (a*dyadic r*R.mesh.minDiameter)*(D*ρ^n) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hold (mul_pos ha (dyadic_pos r)).le)
        (mul_nonneg hD hp)
    _ ≤ (dyadicMesh R r).minDiameter*(D*ρ^n) :=
      mul_le_mul_of_nonneg_right hprep (mul_nonneg hD hp)
    _ ≤ (dyadicMesh R r).minDiameter*min 1 (A*ρ^n/L) :=
      mul_le_mul_of_nonneg_left hfactor
        (Geometry.FixedChart.diameters_pos (by omega) (dyadicMesh R r)).1.le
    _ ≤ _ := hfinal

end RitzPk.Completion.Public.SuppliedFamily
