import RitzPk.MovingPlacement
import RitzPk.MappedSequence

/-! Keep the tests, graded stages, and transport functions literally aligned. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.MovingPlacement
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set
open Completion Completion.Public
open scoped Classical Topology Distributions

variable {d k m : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {M : ℕ → MappedMesh Ω} {ell Λ ν a b : ℝ}
    {G : RegularGeometryConstants} (P : MovingPlacement k C hd M)

theorem signal (j : ℕ) :
    C.signal * C.growth^j ≤ ((P.packet.cert j).output hd).toReal := by
  have hb := ((P.packet.cert j).output_bound hd P.catalogue.reaction_pos).2
  refine le_trans ?_ hb
  rw [P.factor,P.gain,pow_succ]
  exact le_of_eq (by ring)

theorem decay (j : ℕ) :
    ‖H01_gradient Ω (H01_test Ω (P.packet.cert j).input)‖ ≤
      C.sourceEnergy*(1/2:ℝ)^j := by
  apply (P.packet.energy j).trans
  rw [pow_succ]
  exact le_of_eq (by ring)

set_option maxHeartbeats 1200000 in
def aligned (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    (hs : ∀ j, F.stage j = .mapped Ω (M j)) :
    StrongFamily Ω k hd .nonnegative C ell Λ ν := by
  have hl (j : ℕ) (hj : 1 ≤ j) :
      logScale ell (M j).minDiameter ≤ F.logConstant*(1+(j:ℝ)) := by
    have h := F.linearLog j hj
    rw [hs] at h
    exact h
  exact {
    stage j := .mapped Ω (M j)
    inner _ := le_rfl
    source j := (P.packet.cert j).input
    sourceSupport j := (P.packet.cert j).support
    supportInside _ := C.inside
    sourceSign := fun _ j x => (P.packet.family.sourceRange j x).1
    sourceUnit j := (P.packet.cert j).unit
    shape j := by rw [← hs]; exact F.shape j
    minimumPos j hj := by rw [← hs]; exact F.minimumPos j hj
    grading j hj := by rw [← hs]; exact F.grading j hj
    maximumTendsToZero := by simpa only [hs] using F.maximumTendsToZero
    logConstant := F.logConstant
    logConstant_pos := F.logConstant_pos
    linearLog := hl
    growth := fun j _ => P.signal j
    energy := fun _ j _ => P.decay j
    allLogPowers := by
      intro r hr
      have h := same_sequence_polylog (γ := C.growth) (c := C.signal)
        (B := F.logConstant) (hMin := fun j => (M j).minDiameter/ell) (inputNorm := fun _ => 1)
        (outputNorm := fun j => ((P.packet.cert j).output hd).toReal)
        C.growth_gt_one C.signal_pos F.logConstant_pos
        (fun _ _ => rfl) hl (fun j _ => P.signal j) r hr
      simpa only [logScale,mul_one] using! h.1 }

def align_reconstruction {R : FixedRealization Ω}
    {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
    (Y : LocalReconstruction R m F G a b) (T : MovingPlacement k C hd Y.mesh) :
    LocalReconstruction R m (T.aligned F Y.stage) G a b where
  mesh := Y.mesh
  stage _ := rfl
  compatible := Y.compatible
  normalized := Y.normalized
  vertex := Y.vertex
  size := Y.size
  changeMap := Y.changeMap
  start := Y.start
  step := Y.step
  positive := Y.positive
  transportBound := Y.transportBound
  value := Y.value
  lip := Y.lip

theorem literal_sources {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
    (hsame : ∀ j, (F.source j : E d → ℝ) = (P.packet.family.source j : E d → ℝ))
    (ha : F.H01Approximation) (hg : F.GradientConverges)
    (hc : F.H01Converges) (hs : ∀ j, F.stage j = .mapped Ω (M j)) :
    MappedSequence F M (fun j => (P.packet.cert j).input) := by
  obtain ⟨W,hW⟩ := explicit_of_mapped F M hs ha hg hc
  have he : W = (fun j => (P.packet.cert j).input) := by
    funext j
    exact DFunLike.ext' ((hW.sameSource j).trans (hsame j))
  rwa [← he]

end RitzPk.MovingPlacement
