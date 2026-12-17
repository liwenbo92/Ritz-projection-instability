import RitzPk.FitV8Joint
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8
open RitzMain.Analysis.Sobolev Completion Completion.Public Completion.Inputs
open MeasureTheory Set Filter Completion.Geometry.FaithfulLift
open scoped Topology Distributions NNReal
variable {d k q : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
    {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {R : FixedRealization Ω} {K : ℝ≥0} {G : PolynomialGeometryConstants}

def subpackets (D : DisjointPhysicalFamily B k) (m : ℕ) : DisjointPhysicalFamily B k where
  locality := D.locality
  localityBounded := D.localityBounded
  localityInside := D.localityInside
  common := D.common
  commonCompact := D.commonCompact
  commonInside := D.commonInside
  commonLocal := D.commonLocal
  accumulation := D.accumulation
  accumulationInside := D.accumulationInside
  c := D.c
  γ := D.γ
  reaction := D.reaction
  CE := D.CE
  c_pos := D.c_pos
  γ_gt_one := D.γ_gt_one
  reaction_pos := D.reaction_pos
  CE_nonneg := D.CE_nonneg
  stage j := D.stage (2*j+m)
  inner j := D.inner (2*j+m)
  source j := D.source (2*j+m)
  dual j := D.dual (2*j+m)
  host j := D.host (2*j+m)
  hostCompact j := D.hostCompact (2*j+m)
  hostInside j := D.hostInside (2*j+m)
  hostCommon j := D.hostCommon (2*j+m)
  sourceSupport j := D.sourceSupport (2*j+m)
  sourceGradient j := D.sourceGradient (2*j+m)
  dualGradient j := D.dualGradient (2*j+m)
  sourceRange j := D.sourceRange (2*j+m)
  sourcePeak j := D.sourcePeak (2*j+m)
  sourceAtAccumulation j := D.sourceAtAccumulation (2*j+m)
  fullReaction j := D.fullReaction (2*j+m)
  disjoint := fun _ _ h => D.disjoint (by omega)
  energy j := (D.energy _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (by omega : j+1 ≤ 2*j+m+1)) D.CE_nonneg)
  signal j := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ D.γ_gt_one.le (by omega : j+1 ≤ 2*j+m+1)) D.c_pos.le).trans (D.signal _)
  locallyFiniteOff x hx := by
    obtain ⟨U,hU,hu,hf⟩ := D.locallyFiniteOff x hx
    exact ⟨U,hU,hu,hf.preimage (f := fun j : ℕ => 2*j+m)
      (Function.Injective.injOn (by intro i j h; dsimp at h; omega))⟩

theorem sharp_lip (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (S : SharpPolynomialRates X G) (j : ℕ) :
    ∃ L : ℝ≥0, LipschitzWith L (X.globalHomeomorphism j) := by
  let L : ℝ≥0 := ⟨|G.comparison * (F.stage j).maximum^q|,abs_nonneg _⟩
  have hl : LipschitzWith L (fun x => (X.transport j).forward x - x) :=
    LipschitzWith.of_dist_le_mul fun x y => (S.lipschitz j x y).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg)
  refine ⟨L+1,?_⟩
  rw [X.globalMap j]
  simpa only [Pi.add_def,id_eq,sub_add_cancel] using hl.add (LipschitzWith.id (α := E d))

end RitzPk.FitV8
