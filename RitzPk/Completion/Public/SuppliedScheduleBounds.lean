import RitzPk.Completion.Public.SuppliedFamilyConstructionData
import RitzPk.Completion.Core.NearUniformEstimates

/-!
# Quantitative consumers for the same actual prepared sources

The original minimum of each catalogue member remains in PreparedSource.
Only the explicit logarithmic burden of the selected clock absorbs it.
Every estimate below concerns the actual minimum, maximum, source and
complete space of that same constructed RefiningCompletion.

These subordinate consumers introduce no public construction hypothesis.
The final producers call supplied_prepared_sources_from_seed themselves.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open RitzMain.Analysis.ScaleSelection Geometry.FixedGrid
open scoped Classical ENNReal Distributions Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- A later geometric level pays the same literal selected-scale gate. -/
theorem grading_of_later_selected_scale {a b τ Λ ν μ H : ℝ}
    (ha : 0<a) (hb : 0<b) (hτ : 0<τ) (hΛ : 0<Λ) (hν : 1<ν)
    (start m n : ℕ) (hready : selectedScale a b τ Λ ν start n ≤ m)
    (horder : μ≤ H) (hmin : a*dyadic m*τ^n≤μ) (hmax : H≤ b*dyadic m) :
    Λ*H^ν≤μ := by
  have hμ : 0<μ := (mul_pos (mul_pos ha (dyadic_pos m)) (pow_pos hτ n)).trans_le hmin
  have hH : 0<H := hμ.trans_le horder
  have hexp : (selectedScale a b τ Λ ν start n : ℝ)*(ν-1)≤(m : ℝ)*(ν-1) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hready) (sub_pos.mpr hν).le
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ)≤2) hexp
  have hfirst := (selectedScale_ratio_envelope ha hb hτ hΛ hν start n).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (div_nonneg ha.le (Real.rpow_nonneg hb.le _)))
      (pow_nonneg hτ.le n))
  have hratio := hfirst.trans (diameter_ratio_envelope ν m n ha hb hτ hν horder hmin hmax)
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hH ν)).mp hratio

/-- The original minimum contributes precisely exp(-depth). -/
theorem preparedSource_enumeration_minimum
    (hd : 2≤ d) (C : StructuralConstants d Ω) (R : FixedRealization Ω)
    (ell : ℝ) (hell : 0<ell) (q i m : ℕ)
    (a b α ρ β : ℝ) (hα : 0<α) (hρ : 0<ρ)
    (P : PreparedSource hd C R m (enumerationDepth ell R.mesh.minDiameter q i) k a b α ρ β) :
    (α*ell)*dyadic m*(ρ/Real.exp 1)^(enumerationDepth ell R.mesh.minDiameter q i)≤
      P.completion.finalMesh.minDiameter := by
  let n := enumerationDepth ell R.mesh.minDiameter q i
  have hold := enumeration_minimum ell R.mesh.minDiameter hell
    (Geometry.FixedChart.diameters_pos (by omega) R.mesh).1 q i
  calc
    _=α*dyadic m*(ell*Real.exp (-(n : ℝ)))*ρ^n := by
      rw [effective_base_power]
      ring
    _≤α*dyadic m*R.mesh.minDiameter*ρ^n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hold (mul_pos hα (dyadic_pos m)).le) (pow_nonneg hρ.le n)
    _≤_ := P.minimum

/-- The literal slow index retains its finite initial barrier cost. -/
theorem preparedSource_selected_minimum
    (hd : 2≤ d) (C : StructuralConstants d Ω) (B : MappedCatalogue Ω)
    (ell : ℝ) (hell : 0<ell) (q : ℕ→ℕ) (J m : ℕ)
    (a b α ρ β : ℝ) (hα : 0<α) (hρ : 0<ρ)
    (P : PreparedSource hd C
      (B.realization (slowIndex (catalogueObligation ell
        (fun i => (B.realization i).mesh.minDiameter) q) J)) m J k a b α ρ β) :
    (α*ell*Real.exp (-(cumulativeBarrier (catalogueObligation ell
      (fun i => (B.realization i).mesh.minDiameter) q) 0 : ℝ)))*dyadic m*
      (ρ/Real.exp 1)^J≤ P.completion.finalMesh.minDiameter := by
  have hold := selected_minimum ell hell (fun i => (B.realization i).mesh.minDiameter)
    (fun i => (Geometry.FixedChart.diameters_pos (by omega) (B.realization i).mesh).1) q J
  calc
    _=α*dyadic m*(ell*Real.exp (-(cumulativeBarrier
        (catalogueObligation ell (fun i => (B.realization i).mesh.minDiameter) q) 0 : ℝ))*
        Real.exp (-(J : ℝ)))*ρ^J := by rw [effective_base_power]; ring
    _≤α*dyadic m*(B.realization (slowIndex (catalogueObligation ell
        (fun i => (B.realization i).mesh.minDiameter) q) J)).mesh.minDiameter*ρ^J :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hold (mul_pos hα (dyadic_pos m)).le) (pow_nonneg hρ.le J)
    _≤_ := P.minimum

/-- A linear depth clock controls actual logarithmic size at every
source depth. The physical length unit is divided out explicitly. -/
theorem exists_linear_actual_log_bound {α τ : ℝ}
    (hα : 0<α) (hα1 : α≤1) (hτ : 0<τ) (hτ1 : τ<1)
    (offset slope : ℕ) :
    ∃ L : ℝ, 0<L ∧ ∀ (n : ℕ) (ell μ : ℝ), 0<ell → μ≤ ell →
      (α*ell)*dyadic (linearLevel offset slope n)*τ^n≤μ →
      logScale ell μ≤ L*(1+(n : ℝ)) := by
  let L : ℝ := 2+Real.log (1/α)+(offset : ℝ)*Real.log 2+
    (slope : ℝ)*Real.log 2+Real.log (1/τ)
  have hloga : 0≤ Real.log (1/α) :=
    Real.log_nonneg ((le_div_iff₀ hα).mpr (by simpa using hα1))
  have hlogτ : 0≤ Real.log (1/τ) :=
    Real.log_nonneg ((le_div_iff₀ hτ).mpr (by simpa using hτ1.le))
  have hlog2 : 0≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0<L := by
    dsimp only [L]
    linarith [mul_nonneg (Nat.cast_nonneg offset) hlog2,
      mul_nonneg (Nat.cast_nonneg slope) hlog2]
  refine ⟨L,hL,?_⟩
  intro n ell μ hell hsmall hmin
  have hmin' : α*dyadic (linearLevel offset slope n)*τ^n≤μ/ell := by
    apply (le_div_iff₀ hell).mpr
    calc
      _ = (α*ell)*dyadic (linearLevel offset slope n)*τ^n := by ring
      _ ≤ μ := hmin
  have hsmall' : μ/ell≤1 := (div_le_one hell).mpr hsmall
  have hb := log_diameter_bound (linearLevel offset slope n) n hα hτ hsmall' hmin'
  change 1+|Real.log (μ/ell)|≤_
  dsimp only [L]
  simp only [linearLevel,Nat.cast_add,Nat.cast_mul] at hb
  nlinarith [mul_nonneg (Nat.cast_nonneg n) hloga,
    mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (Nat.cast_nonneg offset) hlog2)]

/-- Full graph-norm finite-test approximation on the actual final mesh. -/
theorem preparedSource_finite_tests
    (hd : 2≤ d) (C : StructuralConstants d Ω) (B : MappedCatalogue Ω)
    (tests : DenseTests Ω) (q : ℕ→ℕ) (A : AllLaterRefinementTests B k tests q)
    (hA : ∀ i m,A.mesh i m=dyadicMesh (B.realization i) m)
    (i m n : ℕ) (hm : q i ≤ m) (a b α ρ β : ℝ)
    (P : PreparedSource hd C (B.realization i) m n k a b α ρ β)
    (j : ℕ) (hj : j ≤ i) :
    ∃ v : (P.completion.finalMesh.pkStage k).V,
      ‖H01_test Ω (tests.test j)-(show H01 Ω from v.val)‖≤1/(i+1 : ℝ) := by
  obtain ⟨v,hv⟩ := A.allLater i m hm j hj
  have hprepared : P.completion.prepared=A.mesh i m := P.prepared_eq.trans (hA i m).symm
  have hmem : (show H01 Ω from v.val)∈(P.completion.prepared.pkStage k).V := by
    rw [hprepared]
    exact v.property
  exact ⟨⟨v.val,P.completion.replace.fullSpace_le k hmem⟩,hv⟩

/-- No intermember nesting is used. A cofinal original-member index
and the actual finite-test inclusions suffice on these same meshes. -/
theorem preparedSource_allLater_approximation
    (hd : 2≤ d) (C : StructuralConstants d Ω) (B : MappedCatalogue Ω)
    (tests : DenseTests Ω) (q : ℕ→ℕ) (A : AllLaterRefinementTests B k tests q)
    (hA : ∀ i m,A.mesh i m=dyadicMesh (B.realization i) m)
    (index level depth : ℕ→ℕ) (hindex : Tendsto index atTop atTop)
    (hready : ∀ J,q (index J)≤ level J) (a b α ρ β : ℝ)
    (P : ∀ J,PreparedSource hd C (B.realization (index J)) (level J) (depth J) k a b α ρ β) :
    ∀ u : H01 Ω, ∀ ε : ℝ, 0<ε → ∀ᶠ J in atTop,
      ∃ v : ((P J).completion.finalMesh.pkStage k).V, ‖u-(show H01 Ω from v.val)‖<ε := by
  intro u ε hε
  obtain ⟨j,hj⟩ := tests.dense u (ε/2) (half_pos hε)
  have hsmall : ∀ᶠ J in atTop, 1/(index J+1 : ℝ)<ε/2 :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hindex).eventually
      (gt_mem_nhds (half_pos hε))
  filter_upwards [hsmall,hindex.eventually (eventually_ge_atTop j)] with J hJ hjJ
  obtain ⟨v,hv⟩ := preparedSource_finite_tests hd C B tests q A hA
    (index J) (level J) (depth J) (hready J) a b α ρ β (P J) j hjJ
  refine ⟨v,?_⟩
  calc
    ‖u-(show H01 Ω from v.val)‖=‖(u-H01_test Ω (tests.test j))+(H01_test Ω (tests.test j)-(show H01 Ω from v.val))‖ := by
      congr 1
      abel
    _≤‖u-H01_test Ω (tests.test j)‖+‖H01_test Ω (tests.test j)-(show H01 Ω from v.val)‖ := norm_add_le _ _
    _<ε := by linarith

/-- The ambient-space model at the same actual domain contains exactly
the existing full mapped trial elements; the inclusion is the identity. -/
theorem mapped_mem_ambientSpace_self (M : MappedMesh Ω) (k : ℕ)
    (v : (M.pkStage k).V) :
    (show H01 Ω from v.val)∈(PhysicalStage.mapped Ω M : PhysicalStage d k).ambientSpace Ω (le_refl Ω) := by
  exact ⟨v.val,v.property,by apply Subtype.ext; rfl⟩

/-- The literal squared-energy budget is converted only once to a norm. -/
theorem preparedSource_energy_norm
    (hd : 2≤ d) (C : StructuralConstants d Ω) (R : FixedRealization Ω)
    (m n : ℕ) (a b α ρ β : ℝ)
    (P : PreparedSource hd C R m n k a b α ρ β)
    (hbudget : dyadic m*β^n≤(1/4 : ℝ)^n) (hd3 : 3≤ d) :
    ‖H01_gradient Ω (H01_test Ω P.source)‖≤ C.sourceEnergy*(1/2 : ℝ)^n := by
  apply energy_norm_finish _ C.sourceEnergy (norm_nonneg _) C.sourceEnergy_nonneg n
  exact (P.energy hd3).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbudget (sq_nonneg C.sourceEnergy))

/-- Fineness follows from the actual maxima even for a coarse catalogue. -/
theorem preparedSource_maximum_tends
    (hd : 2≤ d) (C : StructuralConstants d Ω) (B : MappedCatalogue Ω)
    (index level depth : ℕ→ℕ) (hdepth : Tendsto depth atTop atTop)
    (hlevel : ∀ J,depth J≤ level J) (a b α ρ β ell : ℝ)
    (hb : 0<b) (hell : 0<ell)
    (hsize : ∀ i,(B.realization i).mesh.maxDiameter≤ ell)
    (P : ∀ J,PreparedSource hd C (B.realization (index J)) (level J) (depth J) k a b α ρ β) :
    Tendsto (fun J => (P J).completion.finalMesh.maxDiameter) atTop (𝓝 0) := by
  have hlim : Tendsto (fun J => (b*ell)*dyadic (depth J)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (dyadic_tendsto_zero.comp hdepth).const_mul (b*ell)
  refine squeeze_zero (fun J => (Geometry.FixedChart.diameters_pos (by omega)
    (P J).completion.finalMesh).2.le) (fun J => ?_) hlim
  · have hbnd := (preparedSource_maximum hd C _ _ _ k a b α ρ β (P J)).trans
      (mul_le_mul_of_nonneg_left (hsize (index J)) (mul_pos hb (dyadic_pos _)).le)
    have hmono := mul_le_mul_of_nonneg_left (dyadic_le_of_le (hlevel J)) (mul_pos hb hell).le
    exact hbnd.trans (by rw [mul_right_comm b]; exact hmono)

/-- Construct the scheduled physical family from the already produced
sources at the named index, level and depth. No new mesh is selected. -/
def preparedScheduledFamily
    (hd : 2≤ d) (C : StructuralConstants d Ω) (B : MappedCatalogue Ω)
    (index level depth : ℕ→ℕ) (hdepth : Tendsto depth atTop atTop)
    (hpositive : ∀ J,1≤ depth J) (hlevel : ∀ J,depth J≤ level J)
    (a b α ρ β ell : ℝ) (hb : 0<b) (hell : 0<ell)
    (hsize : ∀ i,(B.realization i).mesh.maxDiameter≤ ell)
    (P : ∀ J,PreparedSource hd C (B.realization (index J)) (level J) (depth J) k a b α ρ β)
    (hbudget : ∀ J,dyadic (level J)*β^(depth J)≤(1/4 : ℝ)^(depth J)) :
    ScheduledFamily Ω k hd C where
  stage J := .mapped Ω (P J).completion.finalMesh
  inside _ := le_refl Ω
  source J := (P J).source
  support J := (P J).support
  supportInside _ := C.inside
  unit J := (P J).unit
  shape J := (P J).shape
  depth := depth
  depthPositive := hpositive
  growth J := (P J).growth
  energy hd3 J := preparedSource_energy_norm hd C _ _ _ a b α ρ β (P J) (hbudget J) hd3
  minimumPositive J := preparedSource_minimum_pos hd C _ _ _ k a b α ρ β (P J)
  maximumTendsToZero := preparedSource_maximum_tends hd C B index level depth hdepth hlevel
    a b α ρ β ell hb hell hsize P

end RitzPk.Completion.Public.SuppliedFamily
