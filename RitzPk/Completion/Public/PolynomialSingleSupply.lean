import RitzPk.Completion.Public.PersistentGeometricHistory
import RitzPk.Completion.Core.PolynomialGeometry
import RitzPk.Completion.Core.PolynomialClockData

/-! The one-clock route builds only meshes with the prescribed affine
level sequence. The unrestricted supply remains usable by specialization.
The physical and forgetful exits live below the domain producers. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- A fixed reconstructed reference and a fixed selected original seam
set are retained by every later family. This is stronger than merely
asserting the existence of unrelated stagewise background meshes. -/
def PolynomialStrong (R : FixedRealization Ω) (core seams : Set (E d))
    (B : TopologicalSpace.Opens (E d)) (q k : ℕ)
    (hd : 2 ≤ d) (ell : ℝ) (r : GeometryRegularity) : Prop :=
  ∃ C : StructuralConstants d B, ∃ G : PolynomialGeometryConstants,
    C.support ⊆ core ∧ ∀ Λ ν : ℝ, 0 < Λ → AdmissibleGrading q r ν →
    ∃ F : StrongFamily B k hd .nonnegative C ell Λ ν,
      ∃ X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F,
        X.original = R ∧ X.originalSeams = seams ∧ Nonempty (SharpPolynomialRates X G)

/-- Convert a scalar selection result and pre-grading material into the
original physical statement. No regularity case is inferred by rounding
its critical exponent. -/
theorem PolynomialHistory.Supply.strong {q k : ℕ} {R : FixedRealization Ω}
    {B : TopologicalSpace.Opens (E d)} {core seams : Set (E d)} {err : ℝ → ℝ}
    (Z : PolynomialHistory.Supply R core seams B q k err)
    (hd : 2 ≤ d) (hq : 1 ≤ q) {ell : ℝ} (hell : 0 < ell) (r : GeometryRegularity)
    (select : ∀ (A ν : ℝ), 0 < A → AdmissibleGrading q r ν → ∀ start gap : ℕ,
      ∃ W : PolynomialHistory.Levels q err start gap, W.Paid A ν Z.H.rho) :
    PolynomialStrong R core seams B q k hd ell r := by
  obtain ⟨start,gap,hs,S⟩ := PolynomialHistory.ready_exists Z.H Z.beta_nonneg Z.first
  refine ⟨Z.C,Z.G,Z.support,?_⟩
  intro Λ ν hΛ hν
  have hv := admissibleGrading_gt_one q hq r ν hν
  obtain ⟨W,paid⟩ := select _ ν (PolynomialHistory.charge_pos (ν := ν) Z.H hΛ) hν start gap
  obtain ⟨T,⟨A⟩⟩ := Z.produce hs S.separated W
  exact ⟨T.family S hd hell hΛ hv paid,A.extras S hd hell hΛ hv paid,
    rfl,rfl,⟨A.rates S hd hell hΛ hv paid⟩⟩

/-- One literal clock controls the coarse and boundary scales.  Its
structural minimum constant and amplifier factor precede grading. -/
def PolynomialSingleClockStrong (R : FixedRealization Ω) (core seams : Set (E d))
    (B : TopologicalSpace.Opens (E d)) (q k : ℕ) (hd : 2 ≤ d) (ell : ℝ) : Prop :=
  ∃ C : StructuralConstants d B, ∃ G : PolynomialGeometryConstants,
    ∃ K : SingleClockGeometryConstants, C.support ⊆ core ∧
    ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
    ∃ F : StrongFamily B k hd .nonnegative C ell Λ ν,
      ∃ X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F,
        X.original = R ∧ X.originalSeams = seams ∧ Nonempty (SharpPolynomialRates X G) ∧
          Nonempty (SingleClockPolynomialExtras X K)

theorem PolynomialSingleClockStrong.forget {R : FixedRealization Ω} {core seams : Set (E d)}
    {B : TopologicalSpace.Opens (E d)} {q k : ℕ} {hd : 2 ≤ d} {ell : ℝ}
    (h : PolynomialSingleClockStrong R core seams B q k hd ell) :
    PolynomialStrong R core seams B q k hd ell .topLipschitz := by
  obtain ⟨C,G,K,hcore,h⟩ := h
  refine ⟨C,G,hcore,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,hR,hS,hRates,hClock⟩ := h Λ ν hΛ hν
  exact ⟨F,X,hR,hS,hRates⟩

namespace PolynomialHistory

structure SingleSupply (R : FixedRealization Ω) (core seams : Set (E d))
    (B : TopologicalSpace.Opens (E d)) (q k : ℕ) where
  C : StructuralConstants d B
  G : PolynomialGeometryConstants
  H : PersistentHistoryConstants d k
  support : C.support ⊆ core
  beta : ℝ
  beta_nonneg : 0 ≤ beta
  first : ℕ
  produce : ∀ {start gap : ℕ}, first ≤ start → H.minimumClockGap ≤ gap →
    ∀ W : Levels q (fun t => t^q) start gap, ∀ N M, gap ≤ M →
      W.m = coarse N M → W.r = W.m →
      ∃ T : History Ω C H W beta, Nonempty (Comparison T R seams G)

variable {q k : ℕ} {B : TopologicalSpace.Opens (E d)} {core seams : Set (E d)}
  {R : FixedRealization Ω}

def Supply.singleSupply (Z : Supply R core seams B q k (fun t => t^q)) :
    SingleSupply R core seams B q k where
  C := Z.C
  G := Z.G
  H := Z.H
  support := Z.support
  beta := Z.beta
  beta_nonneg := Z.beta_nonneg
  first := Z.first
  produce := fun hs hg W _ _ _ _ _ => Z.produce hs hg W

def geometricSingleSupply {n : ℕ} {U V : TopologicalSpace.Opens (E (n+1))}
    {F : FixedRealization U} {K S : Set (E (n+1))}
    {H : PersistentHistoryConstants (n+1) k} (hd : 2 ≤ n+1) (q : ℕ)
    (A : Calibration H V) (G : PolynomialGeometryConstants)
    (hs : A.support ⊆ K) (first : ℕ)
    (build : ∀ {s g : ℕ}, first ≤ s → H.minimumClockGap ≤ g →
      ∀ W : Levels q (fun t => t^q) s g, ∀ N M, g ≤ M →
        W.m = coarse N M → W.r = W.m →
        ∃ Y : GeometricRun U A W, Nonempty (Comparison (Y.history hd) F S G)) :
    SingleSupply F K S V q k where
  C := A.structural
  G := G
  H := H
  support := hs
  beta := Calibration.base H
  beta_nonneg := Calibration.base_nonneg H
  first := first
  produce := by
    intro s g hs hg W N M hM hm hr
    obtain ⟨Y, hY⟩ := build hs hg W N M hM hm hr
    exact ⟨Y.history hd, hY⟩

theorem SingleSupply.strong (Z : SingleSupply R core seams B q k)
    (hd : 2 ≤ d) {ell : ℝ} (hell : 0 < ell) :
    PolynomialSingleClockStrong R core seams B q k hd ell := by
  obtain ⟨start,gap,hs,S⟩ := PolynomialHistory.ready_exists Z.H Z.beta_nonneg Z.first
  refine ⟨Z.C,Z.G,PolynomialHistory.singleConstants Z.H,Z.support,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨W,paid,N,M,hM,hm,hr⟩ := PolynomialHistory.single_levels
    (PolynomialHistory.charge_pos (ν := ν) Z.H hΛ) Z.H.rho_pos Z.H.rho_lt_one.le hν q start gap
  obtain ⟨T,⟨A⟩⟩ := Z.produce hs S.separated W N M hM hm hr
  exact ⟨T.family S hd hell hΛ hν paid,A.extras S hd hell hΛ hν paid,rfl,rfl,
    ⟨A.rates S hd hell hΛ hν paid⟩,⟨A.single S hd hell hΛ hν paid N M hM hm hr⟩⟩

end PolynomialHistory
end RitzPk.Completion.Public
