import RitzPk.ChoiceV5Mesh
import RitzPk.FixedV5Series
import RitzPk.MappedSequence
import RitzPk.ChoiceV5Signal
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace RitzPk.AffineInterior.Selection
open Finset Filter
open scoped Classical Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Completion Completion.Inputs
open scoped ENNReal Distributions
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ}

theorem fixed (hd3 : 3 ≤ d) (F : IntrinsicStrongFamily Ω hd .nonnegative C ell Λ ν)
    (M : ℕ → MappedMesh Ω) (he : ∀ j, F.stage j = IntrinsicStage.ofMesh (M j) (fun _ => k)) :
    ∃ u : BaireInput Ω, (∀ z, 0 ≤ u.representative z) ∧
      tsupport (u.representative : E d → ℝ) ⊆ C.support ∧
      ∀ j, 1 ≤ j → C.signal*C.growth^j ≤ 2*(width j : ℝ)^2 *
        (physicalEssentialSup Ω (mappedRitz hd k (M j) u.sobolev)).toReal := by
  letI := BaireInput.complete (M 0).bounded
  choose f hf hnorm henergy hunit using fun j => transfer hd k (M j) (F.stage j) (he j) (F.source j)
  let x := fun j => BaireInput.ofTest (f j)
  obtain ⟨K,_,hK⟩ := BaireInput.ofTest_norm_bound hd (M 0).bounded
  have hB (j) : ‖x j‖ ≤ max ‖x 0‖ (K*(1+C.sourceEnergy)) := by
    by_cases hj : j = 0
    · subst j; exact le_max_left _ _
    have hc := C.sourceEnergy_nonneg
    apply le_max_of_le_right
    apply hK _ _ (by positivity)
    · rw [hunit,F.unit]
      exact ENNReal.one_le_ofReal.mpr (by linarith)
    rw [henergy]
    exact (F.energy hd3 j (Nat.pos_of_ne_zero hj)).trans (by
      linarith [mul_le_of_le_one_right hc (pow_le_one₀
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=j))])
  obtain ⟨a,ha⟩ := simultaneous (fun j => op hd k (M j)) x hB
  have hp (z) := CornerV5.evaluate_graph (converges hB a) z
  refine ⟨total x a,?_,?_,?_⟩
  · intro z
    unfold total
    rw [← (hp z).tsum_eq]
    apply tsum_nonneg
    intro j
    apply mul_nonneg (coef_pos _ _).le
    change 0 ≤ f j z
    rw [hf]
    exact F.sourceSign rfl j z
  · apply closure_minimal _ C.compact.isClosed
    intro z hz
    by_contra hn
    apply hz
    apply (hp z).unique
    have hzero : (fun j => coef a j * (x j).representative z) = fun _ => (0:ℝ) := by
      funext j
      have h : f j z = 0 := by
        rw [hf]
        exact notMem_tsupport_iff_eventuallyEq.mp
          (fun hm => hn (F.support j hm)) |>.eq_of_nhds
      exact mul_eq_zero_of_right _ h
    rw [hzero]
    exact hasSum_zero
  intro j hj
  have h := ha j
  rw [op_norm _ _ _ (total x a)] at h
  exact (F.growth j hj).trans ((hnorm j).symm.trans_le h)

end RitzPk.AffineInterior.Selection
