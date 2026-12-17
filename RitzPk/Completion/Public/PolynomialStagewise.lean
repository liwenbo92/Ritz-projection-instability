import RitzPk.Completion.Public.StagewiseRecovery
import RitzPk.Completion.Inputs.FrozenMovingHost
import RitzPk.Completion.Core.PersistentFixedClock
import RitzPk.Completion.Public.PolynomialImages
import RitzPk.Completion.Geometry.PolynomialSeamNormals
import RitzPk.Completion.Geometry.IntrinsicPresentation

/-! Qualitative moving families. Only the arithmetic Clock is shared with
the exact nested branch. No predecessor, old birth or reference nesting
is part of this geometric interface. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter Metric
open scoped Topology Classical ENNReal Distributions

variable {d k q : ℕ} {Ω B : TopologicalSpace.Opens (E d)}

structure QualitativePolynomialRates {Ω B : TopologicalSpace.Opens (E d)}
    {q k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (G : PolynomialGeometryConstants) where
  chartRadius_eq : X.chartRadius = G.chartRadius
  chartSlope_eq : X.chartSlope = G.chartSlope
  normalized_eq : X.normalizedBound = G.normalized
  transportBound_eq : X.transportNormBound = G.transport
  displacement : ∀ J x, dist ((X.transport J).forward x) x ≤ G.comparison*(F.stage J).maximum
  boundary : ∀ J, hausdorffDist (frontier ((F.stage J).trial.D : Set (E d)))
    (frontier (Ω : Set (E d))) ≤ G.comparison*(F.stage J).maximum
  closure : ∀ J, hausdorffDist (closure ((F.stage J).trial.D : Set (E d)))
    (closure (Ω : Set (E d))) ≤ G.comparison*(F.stage J).maximum
  higherForward : ∀ j, 1 ≤ j → j ≤ q → ∀ J i x,
    x ∈ ((X.mesh J).T i).refCell →
      ‖iteratedFDeriv ℝ j ((X.mesh J).T i).forward x‖ ≤ G.forward j*Metric.diam ((X.mesh J).T i).cell
  inverseDerivatives : ∀ j, 1 ≤ j → j ≤ q+1 → ∀ J i x,
    x ∈ ((X.mesh J).T i).cell →
      ‖iteratedFDeriv ℝ j ((X.mesh J).T i).inverse x‖ ≤
        G.inverse j*(Metric.diam ((X.mesh J).T i).cell)^(-(j : ℝ))

/-- Uniform normals on the actual boundaries, excluding only a surface
null set of fine element seams. This contains no quantitative H^q rate. -/
def QualitativeNormalConvergence {Ω B : TopologicalSpace.Opens (E d)}
    {q k : ℕ} {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
    ∃ exceptional : Set (E d),
      (MeasureTheory.Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) exceptional = 0 ∧
      ∀ x ∈ frontier (Ω : Set (E d)), (X.transport J).forward x ∉ exceptional →
      ∃ n nJ : E d, IsOutwardNormal Ω x n ∧
        IsOutwardNormal (F.stage J).trial.D ((X.transport J).forward x) nJ ∧
        dist nJ n < ε

namespace PolynomialStagewise
open RitzPk.Completion.PersistentFixed
structure Raw (k : ℕ) (C : Constants B) (level : ℕ → ℕ) where
  domain : ℕ → TopologicalSpace.Opens (E d)
  mesh : ∀ J, MappedMesh (domain J)
  inner : ∀ J, domain J ≤ B
  inside : ∀ J, C.support ⊆ (domain J : Set (E d))
  shape : ∀J,(mesh J).ShapeBound C.shape
  minimum : ∀J,C.a*dyadic (level J)*C.rho^J≤(mesh J).minDiameter
  maximum : ∀J,(mesh J).maxDiameter≤C.b*dyadic (level J)
  certificate : ∀J,SignedStageCertificate ((mesh J).pkStage k) C.support
    (C.signal*C.gamma^J) C.reaction
  positive : ∀J x,0≤(certificate J).input x
  energySquared : ∀J,‖H01_gradient (domain J) (H01_test (domain J) (certificate J).input)‖^2≤
    C.energy^2*(dyadic (level J))^(d-2)*C.beta^J

variable {C : Constants B} {Λ ν ell : ℝ} {start : ℕ}
namespace Raw
variable {level : ℕ → ℕ} (H : Raw k C level)
theorem output_growth (hd : 2≤d) (J : ℕ) :
    C.structural.signal*C.structural.growth^J≤((H.certificate J).output hd).toReal := by
  have h := ((H.certificate J).output_bound hd C.reaction_pos).2
  change (C.signal/C.reaction)*C.gamma^J≤_
  convert h using 1 <;> ring

variable (W : Clock C Λ ν start)

theorem mesh_finish
    (H : Raw k C W.level) (ell : ℝ) (hell : 0<ell)
    (hΛ : 0<Λ) (hν : 1<ν) :
    ∃L : ℝ,0<L ∧
      (∀J,1≤J → 0<(H.mesh J).minDiameter ∧
        Λ*((H.mesh J).maxDiameter)^ν≤(H.mesh J).minDiameter ∧
        logScale ell (H.mesh J).minDiameter≤L*(1+(J:ℝ))) ∧
      Tendsto (fun J=>(H.mesh J).maxDiameter) atTop (𝓝 0) := by
  obtain ⟨L,hL,hstage,hfine⟩ := linearLevel_mesh_finish C.a_pos C.a_le_one
    C.b_pos C.rho_pos C.rho_lt_one hΛ hν W.admissibleStart W.offset W.slope
    W.offset_ready W.slope_ge_two W.small W.threshold
    (fun J=>(H.mesh J).minDiameter) (fun J=>(H.mesh J).maxDiameter)
    (fun J _=>⟨(H.mesh J).minDiameter_le_maxDiameter,H.minimum J,H.maximum J⟩)
  refine ⟨L+|Real.log ell|,add_pos_of_pos_of_nonneg hL (abs_nonneg _),?_,hfine⟩
  intro J hJ
  exact ⟨(hstage J hJ).1,(hstage J hJ).2.1,
    logScale_change_unit _ ell L J (hstage J hJ).1 hell (hstage J hJ).2.2⟩

/-- The actual physical exponent is retained in the history record.
Only at this d>=3 consumer is it bounded by one dyadic factor. -/
theorem energy_decay (H : Raw k C W.level)
    (hd3 : 3≤d) (J : ℕ) :
    ‖H01_gradient (H.domain J) (H01_test (H.domain J) (H.certificate J).input)‖≤C.energy*(1/2:ℝ)^J := by
  apply energy_norm_finish _ C.energy (norm_nonneg _) C.energy_nonneg J
  have hdy : dyadic (W.level J)≤1 := by
    unfold dyadic
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hp : (dyadic (W.level J))^(d-2)≤dyadic (W.level J) := by
    simpa only [pow_one] using pow_le_pow_of_le_one
      (dyadic_pos (W.level J)).le hdy (by omega : 1≤d-2)
  calc
    _≤C.energy^2*(dyadic (W.level J))^(d-2)*C.beta^J := H.energySquared J
    _≤C.energy^2*dyadic (W.level J)*C.beta^J :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
        (pow_nonneg C.beta_nonneg J)
    _=C.energy^2*(dyadic (W.level J)*C.beta^J) := by ring
    _≤C.energy^2*(1/4:ℝ)^J :=
      mul_le_mul_of_nonneg_left (W.energyBudget J) (sq_nonneg _)

def family (W : Clock C Λ ν start)
    (H : Raw k C W.level) (hd : 2≤d) (ell : ℝ)
    (hell : 0<ell) (hΛ : 0<Λ) (hν : 1<ν) :
    StrongFamily B k hd .nonnegative C.structural ell Λ ν := by
  let L := Classical.choose (mesh_finish W H ell hell hΛ hν)
  have h := Classical.choose_spec (mesh_finish W H ell hell hΛ hν)
  have hL : 0 < L := h.1
  have hstage := h.2.1
  have hfine := h.2.2
  have hlog : ∀J,1≤J →
      logScale ell (H.mesh J).minDiameter≤L*(1+(J:ℝ)) :=
    fun J hJ=>(hstage J hJ).2.2
  exact {
    stage J := .mapped (H.domain J) (H.mesh J)
    inner := H.inner
    source J := (H.certificate J).input
    sourceSupport J := (H.certificate J).support
    supportInside := H.inside
    sourceSign _ J := H.positive J
    sourceUnit J := (H.certificate J).unit
    shape J := H.shape J
    minimumPos J hJ := (hstage J hJ).1
    grading J hJ := (hstage J hJ).2.1
    maximumTendsToZero := hfine
    logConstant := L
    logConstant_pos := hL
    linearLog := hlog
    growth J _ := H.output_growth hd J
    energy hd3 J _ := energy_decay W H hd3 J
    allLogPowers := by
      intro p hp
      have h := same_sequence_polylog (γ:=C.structural.growth)
        (c:=C.structural.signal) (B:=L)
        (hMin:=fun J=>(H.mesh J).minDiameter/ell)
        (inputNorm:=fun _=>1)
        (outputNorm:=fun J=>((H.certificate J).output hd).toReal)
        C.structural.growth_gt_one C.structural.signal_pos hL
        (fun _ _=>rfl) hlog (fun J _=>H.output_growth hd J) p hp
      simpa only [logScale,mul_one] using! h.1 }

theorem strongFamily (W : Clock C Λ ν start)
    (H : Raw k C W.level) (hd : 2≤d) (ell : ℝ)
    (hell : 0<ell) (hΛ : 0<Λ) (hν : 1<ν) :
    ∃F : StrongFamily B k hd .nonnegative C.structural ell Λ ν,
      ∀J,F.stage J=PhysicalStage.mapped (H.domain J) (H.mesh J) := by
  exact ⟨family W H hd ell hell hΛ hν,fun _=>rfl⟩

end Raw

variable {hd : 2 ≤ d} {D : StructuralConstants d B}
  {F : StrongFamily B k hd .nonnegative D ell Λ ν}

/-- Leave only cellwise rates and actual displacement. The Hausdorff
comparisons follow from the image of the actual open set. -/
structure Estimates (X : MovingPolynomialExtras Ω B q k hd D ell Λ ν F)
    (G : PolynomialGeometryConstants) where
  chartRadius_eq : X.chartRadius = G.chartRadius
  chartSlope_eq : X.chartSlope = G.chartSlope
  normalized_eq : X.normalizedBound = G.normalized
  transportBound_eq : X.transportNormBound = G.transport
  displacement : ∀ J x, dist ((X.transport J).forward x) x ≤ G.comparison*(F.stage J).maximum
  higherForward : ∀ j, 1 ≤ j → j ≤ q → ∀ J i x,
    x ∈ ((X.mesh J).T i).refCell →
      ‖iteratedFDeriv ℝ j ((X.mesh J).T i).forward x‖ ≤ G.forward j*Metric.diam ((X.mesh J).T i).cell
  inverseDerivatives : ∀ j, 1 ≤ j → j ≤ q+1 → ∀ J i x,
    x ∈ ((X.mesh J).T i).cell →
      ‖iteratedFDeriv ℝ j ((X.mesh J).T i).inverse x‖ ≤
        G.inverse j*(Metric.diam ((X.mesh J).T i).cell)^(-(j : ℝ))

def Estimates.finish {X : MovingPolynomialExtras Ω B q k hd D ell Λ ν F}
    {G : PolynomialGeometryConstants} (A : Estimates X G) : QualitativePolynomialRates X G := by
  have h (J : ℕ) :
      hausdorffDist (frontier ((F.stage J).trial.D : Set (E d))) (frontier (Ω : Set (E d))) ≤
        G.comparison*(F.stage J).maximum ∧
      hausdorffDist (closure ((F.stage J).trial.D : Set (E d))) (closure (Ω : Set (E d))) ≤
        G.comparison*(F.stage J).maximum := by
    have hb := dist_nonneg.trans (A.displacement J (0 : E d))
    apply PolynomialHistory.boundary_closure_rates (X.globalHomeomorphism J) (X.domainImage J) hb
    intro x
    rw [show X.globalHomeomorphism J x = (X.transport J).forward x from congrFun (X.globalMap J) x]
    exact A.displacement J x
  exact ⟨A.chartRadius_eq,A.chartSlope_eq,A.normalized_eq,A.transportBound_eq,
    A.displacement,fun J => (h J).1,fun J => (h J).2,A.higherForward,A.inverseDerivatives⟩

/-- The original joins here are empty. The comparison residual is needed
only on the frontier. The target presentation is supplied at order one
and its exceptional set is measured on the moving side. -/
structure Residual (X : MovingPolynomialExtras Ω B q k hd D ell Λ ν F) where
  target : ∀ J, BoundaryPresentation (F.stage J).trial.D 1
  b : ℕ → ℝ
  nonneg : ∀ J, 0 ≤ b J
  small : Tendsto b atTop (𝓝 0)
  frontierBound : ∀ J, ∀ x ∈ frontier (Ω : Set (E d)), ∀ y ∈ frontier (Ω : Set (E d)),
    dist ((X.transport J).forward x - x) ((X.transport J).forward y - y) ≤ b J * dist x y

theorem Residual.normals {X : MovingPolynomialExtras Ω B q k hd D ell Λ ν F}
    (A : Residual X) (P : BoundaryPresentation Ω 1) (joins : P.MixedJoins 1)
    (empty : joins.selected = ∅) : QualitativeNormalConvergence X := by
  obtain ⟨L,η,hL,hη,hmatch⟩ := Geometry.matched_cofactor_normal_bound_any_degree hd P joins
  intro ε he
  have ht : Tendsto (fun J => L*A.b J) atTop (𝓝 0) := by
    simpa only [mul_zero] using A.small.const_mul L
  filter_upwards [A.small.eventually (gt_mem_nhds hη),ht.eventually (gt_mem_nhds he)] with J hj hε
  have hb := A.frontierBound J
  rw [← X.globalMap J] at hb
  obtain ⟨bad,hbad,hgood⟩ := hmatch _ (A.target J) (X.globalHomeomorphism J)
    (A.b J) (A.nonneg J) hj (X.domainImage J) hb
  refine ⟨bad,hbad,?_⟩
  intro x hx hxb
  have hx' : x ∈ frontier (Ω : Set (E d)) \ joins.selected := ⟨hx,by simp [empty]⟩
  rw [← X.globalMap J] at hxb ⊢
  obtain ⟨n,hn,hn'⟩ := hgood x hx' hxb
  exact ⟨joins.normal x,n,joins.normalValid x hx',hn,hn'.trans_lt hε⟩

/-- The geometric construction may take the actual returned mesh as
input through the displayed stage equality. No grading or source result
is needed to construct the stages. -/
def Supply (R : FixedRealization Ω) (B : TopologicalSpace.Opens (E d))
    (q k : ℕ) (hd : 2 ≤ d) (ell : ℝ) (smooth : Bool) : Prop :=
  ∃ C : Constants B, ∃ G : PolynomialGeometryConstants, ∃ start : ℕ,
    ∀ m : ℕ → ℕ, StrictMono m → (∀ J, start ≤ m J) →
      ∃ H : Raw k C m, ∀ Λ ν : ℝ,
        ∀ F : StrongFamily B k hd .nonnegative C.structural ell Λ ν,
        (∀ J, F.stage J = PhysicalStage.mapped (H.domain J) (H.mesh J)) →
        ∃ X : MovingPolynomialExtras Ω B q k hd C.structural ell Λ ν F,
          X.original = R ∧ Nonempty (Estimates X G) ∧
          (smooth = true → X.originalSeams = ∅ ∧ Nonempty (Residual X))

theorem select {R : FixedRealization Ω} {smooth : Bool} (hell : 0 < ell)
    (Z : Supply R B q k hd ell smooth) :
    ∃ G : PolynomialGeometryConstants,
      StrongTheorem B k hd .nonnegative ell (fun C Λ ν F =>
        ∃ X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F,
          X.original = R ∧ Nonempty (QualitativePolynomialRates X G) ∧
            (smooth = true → X.originalSeams = ∅ ∧ Nonempty (Residual X))) := by
  obtain ⟨C,G,start,produce⟩ := Z
  refine ⟨G,C.structural,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨W⟩ := clock_exists C Λ ν hΛ hν start
  obtain ⟨H,hH⟩ := produce W.level W.strictly_increasing W.level_ready
  obtain ⟨F,hF⟩ := Raw.strongFamily W H hd ell hell hΛ hν
  obtain ⟨X,hR,⟨A⟩,extra⟩ := hH Λ ν F hF
  exact ⟨F,X,hR,⟨A.finish⟩,extra⟩

end PolynomialStagewise
end RitzPk.Completion.Public

/-! A sufficient geometric route for P07 and P08. Only affine schedules
with a specified minimum offset and gap enter construction. The source
is a fresh packet of depth J. No common input or nesting of reference
meshes is used. -/
namespace RitzPk.Completion.Public.PolynomialStagewise
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter Metric MeasureTheory
open Geometry.FaithfulLift Geometry.PersistentReference Geometry.PersistentFrozen Inputs
open RitzPk.Completion.PersistentFixed
open scoped Topology Classical ENNReal NNReal Distributions

variable {d k q : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R} {S : EnclosedSeed d k}
  {ell Λ ν : ℝ} {hB : Ω ≤ B} {smooth : Bool}

structure Budget where
  a : ℝ
  b : ℝ
  shape : ℝ
  a_pos : 0 < a
  b_pos : 0 < b
  shape_pos : 0 < shape
  first : ℕ
  gap : ℕ
  G : PolynomialGeometryConstants

def Budget.constants (Z : Budget) (P : PacketBank I S) (hB : Ω ≤ B) : Constants B where
  support := I.support
  compact := I.support_compact
  inside := I.support_inside.trans hB
  a := min Z.a 1
  b := Z.b
  rho := P.frozen.rho
  beta := P.frozen.normBase^2
  signal := P.frozen.signal
  gamma := P.frozen.gamma
  reaction := P.frozen.reaction
  shape := Z.shape
  energy := P.frozen.energy
  a_pos := lt_min Z.a_pos zero_lt_one
  a_le_one := min_le_right _ _
  b_pos := Z.b_pos
  rho_pos := P.frozen.rho_pos
  rho_lt_one := P.frozen.rho_lt_one
  beta_nonneg := sq_nonneg _
  signal_pos := P.frozen.signal_pos
  gamma_gt_one := P.frozen.gamma_gt_one
  reaction_pos := P.frozen.reaction_pos
  shape_pos := Z.shape_pos
  energy_nonneg := P.frozen.energy_pos.le

theorem clock_with_gap (C : Constants B) (hΛ : 0 < Λ) (hν : 1 < ν)
    (first gap : ℕ) : ∃ W : Clock C Λ ν first, gap ≤ W.slope := by
  obtain ⟨W⟩ := clock_exists C Λ ν hΛ hν first
  have hm (j : ℕ) : W.level j ≤ linearLevel W.offset (W.slope+gap) j :=
    Nat.add_le_add le_rfl (Nat.mul_le_mul_right j (Nat.le_add_right _ _))
  refine ⟨{ W with
    slope := W.slope+gap
    slope_ge_two := W.slope_ge_two.trans (Nat.le_add_right _ _)
    threshold := fun j => (W.threshold j).trans (hm j)
    energyBudget := fun j => (mul_le_mul_of_nonneg_right (dyadic_le_of_le (hm j))
      (pow_nonneg C.beta_nonneg j)).trans (W.energyBudget j) },Nat.le_add_left _ _⟩

structure Run (P : PacketBank I S) (Z : Budget) (hB : Ω ≤ B)
    (q : ℕ) (m : ℕ → ℕ) (smooth : Bool) where
  pos : ∀ J, 0 < m J
  domain : ℕ → TopologicalSpace.Opens (E d)
  inner : ∀ J, domain J ≤ B
  mesh : ∀ J, MappedMesh (domain J)
  compatible : ∀ J, (mesh J).FaceToFace ∧ (mesh J).CompatibleMaps ∧ (mesh J).BoundaryFitted
  shape : ∀ J, (mesh J).ShapeBound Z.shape
  size : ∀ J i, Z.a * dyadic (m J) * P.frozen.rho^J ≤ diam ((mesh J).T i).cell ∧
    diam ((mesh J).T i).cell ≤ Z.b * dyadic (m J)
  copy : ∀ J, PacketCopies (packetMesh P (m J) (pos J) J) (mesh J) (dyadic (m J))
  initial : ∀ J, Link R.mesh (mesh J)
  step : ∀ J, Link (mesh J) (mesh (J+1))
  normCost : ∀ J, graphCost d (initial J).L ≤ Z.G.transport
  fixed : ∀ J x, x ∈ I.support → (initial J).e x = x
  testLimit : ∀ φ : TestFunction Ω ℝ ⊤, Tendsto (fun J =>
      ‖H01_inclusion (inner J) (((initial J).transport k).map (H01_test Ω φ)) -
        H01_inclusion hB (H01_test Ω φ)‖) atTop (𝓝 0)
  approximate : ∀ φ : TestFunction Ω ℝ ⊤, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ J in atTop, ∃ v : ((mesh J).pkStage k).V,
        ‖H01_inclusion hB (H01_test Ω φ)-H01_inclusion (inner J) v.val‖ < ε
  polynomial : ∀ J, (mesh J).PolynomialGeometryOn q
  regularCell : ∀ J i, RegularCellExtension ((mesh J).T i) q
  regularInverse : ∀ J i, ∃ U : Set (E d), IsOpen U ∧ ((mesh J).T i).cell ⊆ U ∧
    ContDiffOn ℝ (q+1) ((mesh J).T i).inverse U
  boundaryNodes : ∀ J i s,
    (mesh J).physicalFace i s ⊆ frontier (domain J : Set (E d)) →
    ∀ a : Fin (d+1) → ℕ, (∑ t, a t) = q → (∀ t, t ∉ s → a t = 0) →
      ((mesh J).T i).forward ((q : ℝ)⁻¹ • ∑ t, (a t : ℝ) • (mesh J).vertices i t) ∈
        frontier (Ω : Set (E d))
  commonCharts : ∀ J, HasUniformLipschitzBoundary (domain J : Set (E d))
    Z.G.chartRadius Z.G.chartSlope
  normalized : ∀ J, (mesh J).MetricBounds Z.G.normalized
  displacement : ∀ J x, dist ((initial J).e x) x ≤ Z.G.comparison * (mesh J).maxDiameter
  higherForward : ∀ j, 1 ≤ j → j ≤ q → ∀ J i x, x ∈ ((mesh J).T i).refCell →
    ‖iteratedFDeriv ℝ j ((mesh J).T i).forward x‖ ≤ Z.G.forward j*diam ((mesh J).T i).cell
  inverseDerivatives : ∀ j, 1 ≤ j → j ≤ q+1 → ∀ J i x, x ∈ ((mesh J).T i).cell →
    ‖iteratedFDeriv ℝ j ((mesh J).T i).inverse x‖ ≤
      Z.G.inverse j*(diam ((mesh J).T i).cell)^(-(j : ℝ))
  c1 : smooth = true →
    (∀ J, Nonempty (BoundaryPresentation (domain J) 1)) ∧
    ∃ b : ℕ → ℝ, (∀ J, 0 ≤ b J) ∧ Tendsto b atTop (𝓝 0) ∧
      ∀ J, ∀ x ∈ frontier (Ω : Set (E d)), ∀ y ∈ frontier (Ω : Set (E d)),
        dist ((initial J).e x - x) ((initial J).e y - y) ≤ b J * dist x y

variable {Z : Budget} {P : PacketBank I S} {m : ℕ → ℕ}
namespace Run
variable (Y : Run P Z hB q m smooth)

theorem inside (J : ℕ) : I.support ⊆ (Y.domain J : Set (E d)) := by
  rw [← (Y.initial J).image]
  exact fun x hx => ⟨x,I.support_inside hx,Y.fixed J x hx⟩

def raw (hd : 2 ≤ d) : Raw k (Z.constants P hB) m where
  domain := Y.domain
  mesh := Y.mesh
  inner := Y.inner
  inside := Y.inside
  shape := Y.shape
  minimum J := by
    apply le_csInf (Y.mesh J).diameterValues_nonempty
    rintro _ ⟨i,rfl⟩
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left Z.a 1) (dyadic_pos _).le)
      (pow_nonneg P.frozen.rho_pos.le J)).trans (Y.size J i).1
  maximum J := by
    apply csSup_le (Y.mesh J).diameterValues_nonempty
    rintro _ ⟨i,rfl⟩
    exact (Y.size J i).2
  certificate J := movingCertificate P _ (Y.pos J) J hd (Y.inside J) (Y.compatible J).1
    (Y.compatible J).2.2 (Y.copy J)
  positive J := P.input_nonnegative _ (Y.pos J) J
  energySquared J := by
    have he := moving_energy_eq P _ (Y.pos J) J hd (Y.inside J) (Y.compatible J).1
      (Y.compatible J).2.2 (Y.copy J)
    refine (congrArg (fun t : ℝ => t^2) he).trans_le ?_
    apply (P.input_energySquared hd _ (Y.pos J) J).trans_eq
    change _ = P.frozen.energy^2 * dyadic (m J)^(d-2) * (P.frozen.normBase^2)^J
    have hpow : (P.frozen.normBase^J)^2 = (P.frozen.normBase^2)^J := by
      rw [← pow_mul,← pow_mul,mul_comm J 2]
    rw [mul_pow,hpow]
    ring

end Run

/-- It is enough to produce the actual geometry on positive affine
schedules with a fixed clearance between levels. Neither ell nor the
grading pair is used in defining an admissible run. -/
structure Construction (P : PacketBank I S) (hB : Ω ≤ B) (q : ℕ) (smooth : Bool) where
  budget : Budget
  build : ∀ n r : ℕ, 0 < n → budget.first ≤ n → 2 ≤ r → budget.gap ≤ r →
    Nonempty (Run P budget hB q (linearLevel n r) smooth)

namespace Run
variable {W : Clock (Z.constants P hB) Λ ν Z.first}
  (Y : Run P Z hB q W.level smooth) (hd : 2 ≤ d) (hell : 0 < ell)
  (hΛ : 0 < Λ) (hν : 1 < ν)

def extras : MovingPolynomialExtras Ω B q k hd (Z.constants P hB).structural ell Λ ν
    (Raw.family W (Y.raw hd) hd ell hell hΛ hν) where
  ambientContains := hB
  original := R
  mesh := Y.mesh
  stage_eq _ := rfl
  compatible := Y.compatible
  polynomial := Y.polynomial
  regularCell := Y.regularCell
  regularInverse := Y.regularInverse
  transport j := (Y.initial j).transport k
  backTransport j := (Y.initial j).back
  backRepresentation j := push_ae (Y.initial j).e.symm
    (image_symm _ (Y.initial j).image) (Y.initial j).invLip (Y.initial j).lip
  transport_leftInverse j := (Y.initial j).left k
  transport_rightInverse j := (Y.initial j).right k
  transportNormBound := Z.G.transport
  transportNormBound_pos := Z.G.transport_pos
  forwardNormBound j u := ((Y.initial j).forwardBound k u).trans
    (mul_le_mul_of_nonneg_right (Y.normCost j) (norm_nonneg _))
  inverseNormBound j u := ((Y.initial j).backwardBound u).trans
    (mul_le_mul_of_nonneg_right (Y.normCost j) (norm_nonneg _))
  strongTransport := push_limit hB Y.inner k Y.initial Z.G.transport_pos Y.normCost Y.testLimit
  supportOriginal := I.support_inside
  supportFixed := Y.fixed
  globalHomeomorphism j := (Y.initial j).e
  globalMap _ := rfl
  domainImage j := (Y.initial j).image
  originalSeams := ∅
  seamsClosed := isClosed_empty
  seamsFixed := by simp
  boundaryNodes := Y.boundaryNodes
  chartRadius := Z.G.chartRadius
  chartSlope := Z.G.chartSlope
  commonCharts := Y.commonCharts
  normalizedBound := Z.G.normalized
  normalizedBound_pos := Z.G.normalized_pos
  normalized := Y.normalized
  interstage := walk Y.step k
  cocycle := walk_comp Y.step k
  fixedGradientConvergence := gradient_limit (M := Y.mesh) (k := k) hB Y.inner hd Y.approximate

def estimates : Estimates (Y.extras hd hell hΛ hν) Z.G where
  chartRadius_eq := rfl
  chartSlope_eq := rfl
  normalized_eq := rfl
  transportBound_eq := rfl
  displacement := Y.displacement
  higherForward := Y.higherForward
  inverseDerivatives := Y.inverseDerivatives

theorem if_smooth (hs : smooth = true) :
    Nonempty (Residual (Y.extras hd hell hΛ hν)) := by
  obtain ⟨ht,b,hb,htend,hbound⟩ := Y.c1 hs
  exact ⟨⟨fun j => Classical.choice (ht j),b,hb,htend,hbound⟩⟩

end Run

theorem Construction.select (A : Construction P hB q smooth) (hd : 2 ≤ d)
    (hell : 0 < ell) :
    ∃ G : PolynomialGeometryConstants,
      StrongTheorem B k hd .nonnegative ell (fun C Λ ν F =>
        ∃ X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F,
          X.original = R ∧ Nonempty (QualitativePolynomialRates X G) ∧
            (smooth = true → X.originalSeams = ∅ ∧ Nonempty (Residual X))) := by
  refine ⟨A.budget.G,(A.budget.constants P hB).structural,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨W,hgap⟩ := clock_with_gap (A.budget.constants P hB) hΛ hν
    A.budget.first A.budget.gap
  have hstart := W.requestedStart.trans W.offset_ready
  obtain ⟨Y⟩ := A.build W.offset W.slope ((le_max_right _ _).trans hstart)
    ((le_max_left _ _).trans hstart) W.slope_ge_two hgap
  exact ⟨Raw.family W (Y.raw hd) hd ell hell hΛ hν,
    Run.extras (W := W) Y hd hell hΛ hν,rfl,
    ⟨(Run.estimates (W := W) Y hd hell hΛ hν).finish⟩,
    fun hs => ⟨rfl,Run.if_smooth (W := W) Y hd hell hΛ hν hs⟩⟩

/-- One choice from the actual packet constructor, before selecting
any schedule. No bank uniform in the solution degree is needed. -/
def prepared (I : Grid.InitialReservoir R) (hd : 2 ≤ d) (hk : 1 ≤ k)
    (seed : Nonempty (EnclosedSeed d k)) : PacketBank I (Classical.choice seed) :=
  Classical.choice (packetBank_of_seed I (Classical.choice seed) hd hk)

end RitzPk.Completion.Public.PolynomialStagewise
