import RitzPk.Completion.Core.NearUniformEstimates
import RitzPk.Completion.Public.ScheduledConsequences
import RitzPk.Completion.Public.SuppliedMeshesInterface
import RitzPk.Completion.Public.BackgroundSeed
import RitzPk.Completion.Core.AllDegree

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter MeasureTheory Metric
open RitzMain.Analysis.ScaleSelection
open scoped Topology Distributions ENNReal BigOperators

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- All integer levels are available, with actual two-sided maxima.
The useful tail may be selected after a grading request. -/
structure DyadicSupply (B : SuppliedMappedFamily Ω) (ell : ℝ) where
  (lower upper : ℝ)
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  start : ℕ
  sizes : ∀ m, start ≤ m →
    lower*ell*dyadic m ≤ (B.mesh m).maxDiameter ∧
      (B.mesh m).maxDiameter ≤ upper*ell*dyadic m

/- The unchanged polynomial-geometry consequence is imported from OneHostInterface. -/

structure LinearOneHostSelection (B : SuppliedMappedFamily Ω)
    (N : NormalizedSupply B) {k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) where
  (offset slope : ℕ)
  slope_pos : 1 ≤ slope
  replace : ∀ J, OneHostReplacement (B.mesh (linearLevel offset slope J))
  host_eq : ∀ J, (replace J).host = N.host (linearLevel offset slope J)
  stage_eq : ∀ J, F.stage J = .mapped
    (B.domain (linearLevel offset slope J)) (replace J).mesh

/-- Polynomial varying-domain backgrounds are supplied before k and
grading. Compact exhaustion concerns the ORIGINAL domain O, not all
of the larger common ambient set Omega. -/
structure ControlledPolynomialSupply (O : TopologicalSpace.Opens (E d))
    (B : SuppliedMappedFamily Ω) (q : ℕ) where
  originalInside : O ≤ Ω
  ambientBounded : Bornology.IsBounded (Ω : Set (E d))
  compatible : ∀ m, (B.mesh m).CompatibleMaps ∧ (B.mesh m).BoundaryFitted
  polynomial : ∀ m, (B.mesh m).PolynomialGeometryOn q
  L : ℝ
  L_pos : 0 < L
  normalized : ∀ m, (B.mesh m).MetricBounds L
  regular : ∀ m i, RegularCellExtension ((B.mesh m).T i) 2
  secondConstant : ℝ
  secondConstant_nonneg : 0 ≤ secondConstant
  secondDerivative : ∀ m i x, x ∈ ((B.mesh m).T i).refCell →
    ‖iteratedFDeriv ℝ 2 ((B.mesh m).T i).forward x‖ ≤
      secondConstant*(Metric.diam ((B.mesh m).T i).cell)^2
  forwardConstant : ℕ → ℝ
  forwardConstant_nonneg : ∀ j, 0 ≤ forwardConstant j
  forwardDerivative : ∀ j : ℕ, 2 ≤ j → j ≤ q → ∀ m i x,
    x ∈ ((B.mesh m).T i).refCell →
      ‖iteratedFDeriv ℝ j ((B.mesh m).T i).forward x‖ ≤
        forwardConstant j*(Metric.diam ((B.mesh m).T i).cell)^j
  exhaustive : ∀ K : Set (E d), IsCompact K → K ⊆ (O : Set (E d)) →
    ∀ᶠ m in atTop, K ⊆ (B.domain m : Set (E d))

structure ExteriorPowerFamily (B : SuppliedMappedFamily Ω) (k : ℕ)
    (hd : 2 ≤ d) (C : StructuralConstants d Ω) (ell Λ ν : ℝ) where
  family : ScheduledFamily Ω k hd C
  start : ℕ
  replace : ∀ j, OneHostReplacement (B.mesh (start+j))
  stage_eq : ∀ j, family.stage j = .mapped (B.domain (start+j)) (replace j).mesh
  grading : ∀ j, Λ*((family.stage j).maximum)^ν ≤ (family.stage j).minimum
  delta : ℝ
  delta_pos : 0 < delta
  depth_formula : ∀ j, family.depth j =
    ⌊delta*Real.log (ell/(B.mesh (start+j)).maxDiameter)⌋₊
  (powerConstant exponent : ℝ)
  powerConstant_pos : 0 < powerConstant
  exponent_pos : 0 < exponent
  power : ∀ j, powerConstant*(ell/(family.stage j).minimum)^exponent ≤ family.output j
  allLogPowers : family.AllLogPowers ell

/-- Unlike SuppliedMappedFamily, this catalogue has no H_i -> 0 premise.
Every member represents the same actual bounded open set, including the
actual boundary convention. Uniform physical shapes are explicit. -/
structure MappedCatalogue (Ω : TopologicalSpace.Opens (E d)) where
  realization : ℕ → FixedRealization Ω
  shape : ℝ
  shape_pos : 0 < shape
  shapes : ∀ i, (realization i).mesh.ShapeBound shape

namespace MappedCatalogue
def GloballyNormalized (B : MappedCatalogue Ω) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ i, (B.realization i).mesh.MetricBounds L
end MappedCatalogue

structure RefiningCompletion (R : FixedRealization Ω) (m : ℕ) (a b : ℝ) where
  prepared : MappedMesh Ω
  restriction : FixedRefinement R prepared
  maximum : prepared.maxDiameter ≤ b*dyadic m*R.mesh.maxDiameter
  minimum : a*dyadic m*R.mesh.minDiameter ≤ prepared.minDiameter
  replace : OneHostReplacement prepared

namespace RefiningCompletion
variable {R : FixedRealization Ω} {m : ℕ} {a b : ℝ}

def finalMesh (P : RefiningCompletion R m a b) : MappedMesh Ω := P.replace.mesh

theorem original_space_le (P : RefiningCompletion R m a b) (k : ℕ) :
    (R.mesh.pkStage k).V ≤ (P.finalMesh.pkStage k).V :=
  (P.restriction.fullSpace_le k).trans (P.replace.fullSpace_le k)

/-- A supplied approximation survives the actual full-space inclusion.
This theorem supplies no approximant for a badly parametrized sequence. -/
theorem retains_approximant (P : RefiningCompletion R m a b) (k : ℕ)
    (u : H01 Ω) (ε : ℝ) (v : (R.mesh.pkStage k).V)
    (h : ‖u-(show H01 Ω from v.val)‖ < ε) :
    ∃ w : (P.finalMesh.pkStage k).V, ‖u-(show H01 Ω from w.val)‖ < ε :=
  ⟨⟨v.val,P.original_space_le k v.property⟩,h⟩
end RefiningCompletion

/-- Array index i represents source label i+1 in (10.G4). -/
def enumerationDepth (ell mu : ℝ) (obligation i : ℕ) : ℕ :=
  i+1+⌈max (Real.log (ell/mu)) (obligation : ℝ)⌉₊

theorem enumerationDepth_label (ell mu : ℝ) (q i : ℕ) :
    i+1 ≤ enumerationDepth ell mu q i := by unfold enumerationDepth; omega

theorem enumerationDepth_log (ell mu : ℝ) (q i : ℕ) :
    Real.log (ell/mu) ≤ (enumerationDepth ell mu q i : ℝ) := by
  have h := (le_max_left (Real.log (ell/mu)) (q : ℝ)).trans
    (Nat.le_ceil (max (Real.log (ell/mu)) (q : ℝ)))
  unfold enumerationDepth
  push_cast
  linarith

theorem enumerationDepth_obligation (ell mu : ℝ) (q i : ℕ) :
    q ≤ enumerationDepth ell mu q i := by
  have h := (le_max_right (Real.log (ell/mu)) (q : ℝ)).trans
    (Nat.le_ceil (max (Real.log (ell/mu)) (q : ℝ)))
  have h' : q ≤ ⌈max (Real.log (ell/mu)) (q : ℝ)⌉₊ := by exact_mod_cast h
  unfold enumerationDepth
  omega

structure DenseTests (Ω : TopologicalSpace.Opens (E d)) where
  test : ℕ → TestFunction Ω ℝ ⊤
  dense : ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε →
    ∃ j, ‖u-H01_test Ω (test j)‖ < ε

structure AllLaterRefinementTests (B : MappedCatalogue Ω) (k : ℕ)
    (tests : DenseTests Ω) (threshold : ℕ → ℕ) where
  mesh : ℕ → ℕ → MappedMesh Ω
  original : ∀ i r, FixedRefinement (B.realization i) (mesh i r)
  inclusion : ∀ i r s, r ≤ s →
    ((mesh i r).pkStage k).V ≤ ((mesh i s).pkStage k).V
  allLater : ∀ i r, threshold i ≤ r → ∀ j, j ≤ i →
    ∃ v : ((mesh i r).pkStage k).V,
      ‖H01_test Ω (tests.test j)-(show H01 Ω from v.val)‖ ≤ 1/(i+1 : ℝ)

theorem AllLaterRefinementTests.survives_insertion
    {B : MappedCatalogue Ω} {k : ℕ} {tests : DenseTests Ω} {threshold : ℕ → ℕ}
    (A : AllLaterRefinementTests B k tests threshold) (i r : ℕ) (hr : threshold i ≤ r)
    (R : OneHostReplacement (A.mesh i r)) (j : ℕ) (hj : j ≤ i) :
    ∃ v : (R.mesh.pkStage k).V,
      ‖H01_test Ω (tests.test j)-(show H01 Ω from v.val)‖ ≤ 1/(i+1 : ℝ) := by
  obtain ⟨v,hv⟩ := A.allLater i r hr j hj
  exact ⟨⟨v.val,R.fullSpace_le k v.property⟩,hv⟩

structure EveryMemberCompletion (B : MappedCatalogue Ω) (k : ℕ)
    (hd : 2 ≤ d) (C : StructuralConstants d Ω) (ell Λ ν : ℝ)
    (requested : ℕ → ℕ) where
  family : ScheduledFamily Ω k hd C
  tests : DenseTests Ω
  obligation : ℕ → ℕ
  requested_le : ∀ i, requested i ≤ obligation i
  refinementTests : AllLaterRefinementTests B k tests obligation
  (offset slope : ℕ)
  slope_pos : 1 ≤ slope
  (refLower refUpper : ℝ)
  refLower_pos : 0 < refLower
  refUpper_pos : 0 < refUpper
  depth_formula : ∀ i, family.depth i =
    enumerationDepth ell (B.realization i).mesh.minDiameter (obligation i) i
  completion : ∀ i, RefiningCompletion (B.realization i)
    (linearLevel offset slope (family.depth i)) refLower refUpper
  prepared_eq : ∀ i, (completion i).prepared =
    refinementTests.mesh i (linearLevel offset slope (family.depth i))
  stage_eq : ∀ i, family.stage i = .mapped Ω (completion i).finalMesh
  grading : ∀ i, Λ*((family.stage i).maximum)^ν ≤ (family.stage i).minimum
  finiteTests : ∀ i j, j ≤ i → ∃ v : ((completion i).finalMesh.pkStage k).V,
    ‖H01_test Ω (tests.test j)-(show H01 Ω from v.val)‖ ≤ 1/(i+1 : ℝ)
  approximation : family.Approximation
  logConstant : ℝ
  logConstant_pos : 0 < logConstant
  log_actual_depth : ∀ i, family.logSize ell i ≤ logConstant*(1+(family.depth i : ℝ))
  (powerConstant exponent : ℝ)
  powerConstant_pos : 0 < powerConstant
  exponent_pos : 0 < exponent
  power : ∀ i, powerConstant*(ell/(family.stage i).minimum)^exponent ≤ family.output i
  allLogPowers : family.AllLogPowers ell

def cumulativeBarrier (q : ℕ → ℕ) (i : ℕ) : ℕ :=
  i+Geometry.retainedThreshold q i

theorem cumulativeBarrier_obligation (q : ℕ → ℕ) (i : ℕ) :
    q i ≤ cumulativeBarrier q i :=
  (Geometry.le_retainedThreshold q le_rfl).trans (Nat.le_add_left _ _)

theorem cumulativeBarrier_strictMono (q : ℕ → ℕ) : StrictMono (cumulativeBarrier q) := by
  intro i j hij
  have hm := Geometry.retainedThreshold_mono q hij.le
  unfold cumulativeBarrier
  omega

def slowCandidates (q : ℕ → ℕ) (J : ℕ) : Finset ℕ :=
  (Finset.range (J+cumulativeBarrier q 0+1)).filter
    (fun i => cumulativeBarrier q i ≤ J+cumulativeBarrier q 0)

theorem zero_mem_slowCandidates (q : ℕ → ℕ) (J : ℕ) : 0 ∈ slowCandidates q J := by
  simp only [slowCandidates,Finset.mem_filter,Finset.mem_range]
  omega

/-- Selecting only among finitely many labels prevents a hidden infinite
maximum. The offset permits the initial original background. -/
def slowIndex (q : ℕ → ℕ) (J : ℕ) : ℕ :=
  (slowCandidates q J).max' ⟨0,zero_mem_slowCandidates q J⟩

theorem slowIndex_mem (q : ℕ → ℕ) (J : ℕ) : slowIndex q J ∈ slowCandidates q J :=
  Finset.max'_mem _ _

theorem slowIndex_barrier (q : ℕ → ℕ) (J : ℕ) :
    cumulativeBarrier q (slowIndex q J) ≤ J+cumulativeBarrier q 0 :=
  (Finset.mem_filter.mp (slowIndex_mem q J)).2

theorem slowIndex_monotone (q : ℕ → ℕ) : Monotone (slowIndex q) := by
  intro i j hij
  apply Finset.le_max'
  have hm := slowIndex_mem q i
  simp only [slowCandidates,Finset.mem_filter,Finset.mem_range] at hm ⊢
  omega

theorem slowIndex_cofinal (q : ℕ → ℕ) : Tendsto (slowIndex q) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop (cumulativeBarrier q N)] with J hJ
  apply Finset.le_max'
  have hN : N ≤ cumulativeBarrier q N := by unfold cumulativeBarrier; omega
  simp only [slowCandidates,Finset.mem_filter,Finset.mem_range]
  omega

structure SlowSelection (q : ℕ → ℕ) where
  index : ℕ → ℕ
  monotone : Monotone index
  cofinal : Tendsto index atTop atTop
  offset : ℕ
  barrier : ∀ J, cumulativeBarrier q (index J) ≤ J+offset

theorem slowSelection_exists (q : ℕ → ℕ) :
    ∃ S : SlowSelection q, S.index = slowIndex q := by
  exact ⟨⟨slowIndex q,slowIndex_monotone q,slowIndex_cofinal q,
    cumulativeBarrier q 0,slowIndex_barrier q⟩,rfl⟩

structure SelectedRefiningCompletion (B : MappedCatalogue Ω) {k : ℕ}
    {hd : 2 ≤ d} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}
    (F : StrongFamily Ω k hd .real C ell Λ ν) (requested : ℕ → ℕ) where
  index : ℕ → ℕ
  monotone : Monotone index
  cofinal : Tendsto index atTop atTop
  tests : DenseTests Ω
  obligation : ℕ → ℕ
  requested_le : ∀ i, requested i ≤ obligation i
  refinementTests : AllLaterRefinementTests B k tests obligation
  (offset slope : ℕ)
  slope_pos : 1 ≤ slope
  (refLower refUpper : ℝ)
  refLower_pos : 0 < refLower
  refUpper_pos : 0 < refUpper
  requested_met : ∀ J, requested (index J) ≤ linearLevel offset slope J
  obligation_met : ∀ J, obligation (index J) ≤ linearLevel offset slope J
  completion : ∀ J, RefiningCompletion (B.realization (index J))
    (linearLevel offset slope J) refLower refUpper
  prepared_eq : ∀ J, (completion J).prepared =
    refinementTests.mesh (index J) (linearLevel offset slope J)
  stage_eq : ∀ J, F.stage J = .mapped Ω (completion J).finalMesh
  approximation : F.H01Approximation
  convergence : F.H01Converges

structure GradingIndependentCompletion (B : MappedCatalogue Ω) (k : ℕ)
    (hd : 2 ≤ d) (C : StructuralConstants d Ω) (ell : ℝ) where
  family : ScheduledFamily Ω k hd C
  tests : DenseTests Ω
  obligation : ℕ → ℕ
  refinementTests : AllLaterRefinementTests B k tests obligation
  depth_formula : ∀ i, family.depth i =
    enumerationDepth ell (B.realization i).mesh.minDiameter (obligation i) i
  (refLower refUpper : ℝ)
  refLower_pos : 0 < refLower
  refUpper_pos : 0 < refUpper
  offset : ℕ
  energySlope : ℝ
  energySlope_ge_one : 1 ≤ energySlope
  level : ℕ → ℕ
  level_formula : ∀ i, level i = offset +
    ⌈(family.depth i : ℝ)*(energySlope+Real.log ((family.depth i : ℝ)+2)/Real.log 2)⌉₊
  completion : ∀ i, RefiningCompletion (B.realization i) (level i) refLower refUpper
  prepared_eq : ∀ i, (completion i).prepared = refinementTests.mesh i (level i)
  stage_eq : ∀ i, family.stage i = .mapped Ω (completion i).finalMesh
  depth_ge_label : ∀ i, i+1 ≤ family.depth i
  everyGrading : family.EveryGrading
  approximation : family.Approximation
  allLogPowers : family.AllLogPowers ell
  logConstant : ℝ
  logConstant_pos : 0 < logConstant
  log_actual_depth : ∀ i, family.logSize ell i ≤
    logConstant*(family.depth i : ℝ)*Real.log ((family.depth i : ℝ)+2)
  (lowerConstant lowerExponent : ℝ)
  lowerConstant_pos : 0 < lowerConstant
  lowerExponent_pos : 0 < lowerExponent
  logarithmicGrowth : ∀ᶠ i in atTop,
    lowerConstant*Real.exp (lowerExponent*family.logSize ell i/
      Real.log (2+family.logSize ell i)) ≤ family.output i

end RitzPk.Completion.Public
