import RitzPk.Theorems.AffineEndpoints
import RitzPk.Theorems.MappedEndpoints

/-!
# Common physical meanings of the public family statements

Every stage below contains an actual finite affine or mapped mesh.  Its
trial space, extrema and shape are computed from that mesh.  A family
cannot substitute an arbitrary subspace, operator or scalar diameter.
The ambient operator is the gradient-load solve followed by zero extension.
No restriction of arbitrary ambient H01 data to H01 of an inner domain is
used.  Source candidates: no new Lean acceptance has been performed.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal Distributions Topology

inductive PhysicalStage (d k : ℕ) where
  | affine (D : TopologicalSpace.Opens (E d))
      (bounded : Bornology.IsBounded (D : Set (E d))) (mesh : BoundaryFittedMesh D)
  | mapped (D : TopologicalSpace.Opens (E d)) (mesh : MappedMesh D)

namespace PhysicalStage
variable {d k : ℕ}

def domain : PhysicalStage d k → TopologicalSpace.Opens (E d)
  | .affine D _ _ => D
  | .mapped D _ => D

def trial : PhysicalStage d k → TrialStage d
  | .affine D hD M => affineTrialStage D hD k M
  | .mapped _ M => M.pkStage k

@[simp] theorem trial_domain (T : PhysicalStage d k) : T.trial.D = T.domain := by
  cases T <;> rfl

def minimum : PhysicalStage d k → ℝ
  | .affine _ _ M => M.minDiameter
  | .mapped _ M => M.minDiameter

def maximum : PhysicalStage d k → ℝ
  | .affine _ _ M => M.maxDiameter
  | .mapped _ M => M.maxDiameter

def ShapeBound (T : PhysicalStage d k) (κ : ℝ) : Prop :=
  match T with
  | .affine _ _ M => M.ShapeBound κ
  | .mapped _ M => M.ShapeBound κ

def IsAffine : PhysicalStage d k → Prop
  | .affine _ _ _ => True
  | .mapped _ _ => False

/-- Geometric compatibility is separate from the intrinsic full space. -/
def IsCompatible : PhysicalStage d k → Prop
  | .affine _ _ _ => True
  | .mapped _ M => M.FaceToFace ∧ M.CompatibleMaps ∧ M.BoundaryFitted

def HasPolynomialGeometry (T : PhysicalStage d k) (q : ℕ) : Prop :=
  match T with
  | .affine _ _ _ => 1 ≤ q
  | .mapped _ M => M.PolynomialGeometryOn q

def sourceNorm (T : PhysicalStage d k) (w : TestFunction T.trial.D ℝ ⊤) : ℝ≥0∞ :=
  eLpNorm (w : E d → ℝ) ∞ (volume.restrict (T.trial.D : Set (E d)))

def output (T : PhysicalStage d k) (hd : 2 ≤ d)
    (w : TestFunction T.trial.D ℝ ⊤) : ℝ≥0∞ :=
  physicalEssentialSup T.trial.D (T.trial.ritz hd (H01_test T.trial.D w))

theorem output_finite (T : PhysicalStage d k) (hd : 2 ≤ d)
    (w : TestFunction T.trial.D ℝ ⊤) : T.output hd w ≠ ⊤ :=
  T.trial.supFinite ⟨_, T.trial.ritz_mem hd _⟩

def ambientOperator (T : PhysicalStage d k) (Ω : TopologicalSpace.Opens (E d))
    (h : T.trial.D ≤ Ω) (hd : 2 ≤ d) : H01 Ω →L[ℝ] H01 Ω :=
  T.trial.ambientRitz Ω h hd

def ambientSpace (T : PhysicalStage d k) (Ω : TopologicalSpace.Opens (E d))
    (h : T.trial.D ≤ Ω) : Submodule ℝ (H01 Ω) :=
  extendedTrial T.trial.D Ω h T.trial.V

end PhysicalStage

inductive SourceSign where
  | real
  | nonnegative
  deriving DecidableEq

/-- All these constants, including the support, precede the grading pair. -/
structure StructuralConstants (d : ℕ) (Ω : TopologicalSpace.Opens (E d)) where
  support : Set (E d)
  compact : IsCompact support
  inside : support ⊆ (Ω : Set (E d))
  signal : ℝ
  growth : ℝ
  shape : ℝ
  sourceEnergy : ℝ
  signal_pos : 0 < signal
  growth_gt_one : 1 < growth
  shape_pos : 0 < shape
  sourceEnergy_nonneg : 0 ≤ sourceEnergy

def logScale (ell mu : ℝ) : ℝ := 1 + |Real.log (mu / ell)|

theorem logScale_ge_one (ell mu : ℝ) : 1 ≤ logScale ell mu := by
  unfold logScale
  linarith [abs_nonneg (Real.log (mu / ell))]

/-- Complete strong sequence data with the physical meanings fixed above.
The existence of this structure is a public goal, never an admission
hypothesis of an unconditional domain theorem.  Stage zero is harmless;
the displayed strong estimates are required for every J >= 1. -/
structure StrongFamily {d : ℕ} (Ω : TopologicalSpace.Opens (E d)) (k : ℕ)
    (hd : 2 ≤ d) (sign : SourceSign) (C : StructuralConstants d Ω)
    (ell Λ ν : ℝ) where
  stage : ℕ → PhysicalStage d k
  inner : ∀ J, (stage J).trial.D ≤ Ω
  source : ∀ J, TestFunction (stage J).trial.D ℝ ⊤
  sourceSupport : ∀ J, tsupport (source J : E d → ℝ) ⊆ C.support
  supportInside : ∀ J, C.support ⊆ ((stage J).trial.D : Set (E d))
  sourceSign : sign = .nonnegative → ∀ J x, 0 ≤ source J x
  sourceUnit : ∀ J, (stage J).sourceNorm (source J) = 1
  shape : ∀ J, (stage J).ShapeBound C.shape
  minimumPos : ∀ J, 1 ≤ J → 0 < (stage J).minimum
  grading : ∀ J, 1 ≤ J → Λ * ((stage J).maximum) ^ ν ≤ (stage J).minimum
  maximumTendsToZero : Tendsto (fun J => (stage J).maximum) atTop (𝓝 0)
  logConstant : ℝ
  logConstant_pos : 0 < logConstant
  linearLog : ∀ J, 1 ≤ J → logScale ell (stage J).minimum ≤ logConstant * (1 + (J : ℝ))
  growth : ∀ J, 1 ≤ J → C.signal * C.growth ^ J ≤ ((stage J).output hd (source J)).toReal
  energy : 3 ≤ d → ∀ J, 1 ≤ J →
    ‖H01_gradient (stage J).trial.D (H01_test _ (source J))‖ ≤ C.sourceEnergy * (1 / 2 : ℝ) ^ J
  allLogPowers : ∀ p : ℝ, 0 ≤ p →
    Tendsto (fun J => ((stage J).output hd (source J)).toReal /
      (logScale ell (stage J).minimum) ^ p) atTop atTop

namespace StrongFamily
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {sign : SourceSign} {C : StructuralConstants d Ω} {ell Λ ν : ℝ}

def Exact (F : StrongFamily Ω k hd sign C ell Λ ν) : Prop :=
  ∀ J, (F.stage J).trial.D = Ω

def Affine (F : StrongFamily Ω k hd sign C ell Λ ν) : Prop :=
  ∀ J, (F.stage J).IsAffine

def Compatible (F : StrongFamily Ω k hd sign C ell Λ ν) : Prop :=
  ∀ J, (F.stage J).IsCompatible

def DomainNested (F : StrongFamily Ω k hd sign C ell Λ ν) : Prop :=
  Monotone (fun J => (F.stage J).trial.D)

def LiteralSpaceNested (F : StrongFamily Ω k hd sign C ell Λ ν) : Prop :=
  Monotone (fun J => (F.stage J).ambientSpace Ω (F.inner J))

def GradientConverges (F : StrongFamily Ω k hd sign C ell Λ ν) : Prop :=
  ∀ u : H01 Ω, Tendsto (fun J =>
    ‖H01_gradient Ω (u - (F.stage J).ambientOperator Ω (F.inner J) hd u)‖)
    atTop (𝓝 0)

def H01Converges (F : StrongFamily Ω k hd sign C ell Λ ν) : Prop :=
  ∀ u : H01 Ω, Tendsto (fun J =>
    ‖u - (F.stage J).ambientOperator Ω (F.inner J) hd u‖) atTop (𝓝 0)

def H01Approximation (F : StrongFamily Ω k hd sign C ell Λ ν) : Prop :=
  ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
    ∃ v : (F.stage J).ambientSpace Ω (F.inner J), ‖u - (v : H01 Ω)‖ < ε

theorem positive_source (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) (J : ℕ) (x : E d) :
    0 ≤ F.source J x := F.sourceSign rfl J x

theorem finite_output (F : StrongFamily Ω k hd sign C ell Λ ν) (J : ℕ) :
    (F.stage J).output hd (F.source J) ≠ ⊤ := (F.stage J).output_finite hd (F.source J)

/-- The comparison constant is chosen after the same family, without
reindexing or choosing a new mesh for the logarithmic power. -/
theorem eventually_above_ratio (F : StrongFamily Ω k hd sign C ell Λ ν)
    (p A : ℝ) (hp : 0 ≤ p) : ∀ᶠ J in atTop,
      A < ((F.stage J).output hd (F.source J)).toReal /
        (logScale ell (F.stage J).minimum) ^ p :=
  (F.allLogPowers p hp).eventually (eventually_gt_atTop A)

/-- Negative logarithmic powers follow on the same family because
logScale is at least one. No new meshes or reindexing are selected. -/
theorem all_real_log_powers (F : StrongFamily Ω k hd sign C ell Λ ν) (p : ℝ) :
    Tendsto (fun J => ((F.stage J).output hd (F.source J)).toReal /
      (logScale ell (F.stage J).minimum)^p) atTop atTop := by
  by_cases hp : 0 ≤ p
  · exact F.allLogPowers p hp
  have hbase : Tendsto (fun J => ((F.stage J).output hd (F.source J)).toReal) atTop atTop := by
    simpa only [Real.rpow_zero, div_one] using F.allLogPowers 0 (by norm_num)
  apply tendsto_atTop_mono' atTop (Eventually.of_forall ?_) hbase
  intro J
  have hlog := logScale_ge_one ell (F.stage J).minimum
  have hpos : 0 < (logScale ell (F.stage J).minimum)^p :=
    Real.rpow_pos_of_pos (by linarith) _
  have hpow : (logScale ell (F.stage J).minimum)^p ≤ 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_le_rpow_of_exponent_le hlog (le_of_lt (lt_of_not_ge hp))
  simpa only [div_one] using div_le_div_of_nonneg_left ENNReal.toReal_nonneg hpos hpow

/-- Forgetting positivity keeps every numerical and geometric witness. -/
def forgetSign (F : StrongFamily Ω k hd .nonnegative C ell Λ ν) :
    StrongFamily Ω k hd .real C ell Λ ν :=
  { F with sourceSign := by intro h; cases h }

end StrongFamily

/-- Geometry extras depend on the actual returned family.  Each endpoint
supplies a concrete predicate here, not a bare promise named `admitted`. -/
def StrongTheorem {d : ℕ} (Ω : TopologicalSpace.Opens (E d)) (k : ℕ)
    (hd : 2 ≤ d) (sign : SourceSign) (ell : ℝ)
    (extras : ∀ C : StructuralConstants d Ω, ∀ Λ ν : ℝ,
      StrongFamily Ω k hd sign C ell Λ ν → Prop) : Prop :=
  ∃ C : StructuralConstants d Ω, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ F : StrongFamily Ω k hd sign C ell Λ ν, extras C Λ ν F

end RitzPk.Completion
