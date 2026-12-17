import RitzPk.ChoiceV5Input
import RitzPk.FixedV5Series
import RitzPk.MappedSequence
import RitzPk.ChoiceV5Growth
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

def FixedOnMeshes (hd : 2 ≤ d) (k : ℕ) (M : ℕ → MappedMesh Ω)
    (C : StructuralConstants d Ω) (ell : ℝ) : Prop :=
  ∃ u : BaireInput Ω, (∀ z, 0 ≤ u.representative z) ∧
    tsupport (u.representative : E d → ℝ) ⊆ C.support ∧ physicalEssentialSup Ω u.sobolev = 1 ∧
    (∀ b : ℝ, 1 < b → b < C.growth → ∀ᶠ j in atTop,
      b^j ≤ (physicalEssentialSup Ω (mappedRitz hd k (M j) u.sobolev)).toReal) ∧
    ∀ p : ℝ, Tendsto (fun j =>
      (physicalEssentialSup Ω (mappedRitz hd k (M j) u.sobolev)).toReal /
      (logScale ell (M j).minDiameter)^p) atTop atTop

theorem unit (hd3 : 3 ≤ d) (F : IntrinsicStrongFamily Ω hd .nonnegative C ell Λ ν)
    (M : ℕ → MappedMesh Ω) (he : ∀ j, F.stage j = IntrinsicStage.ofMesh (M j) (fun _ => k)) :
    FixedOnMeshes hd k M C ell := by
  obtain ⟨u,hu,hs,hg⟩ := fixed hd3 F M he
  have hn : u ≠ 0 := by
    intro h
    have h1 := hg 1 le_rfl
    rw [← op_norm,h,map_zero,norm_zero,mul_zero,pow_one] at h1
    exact (mul_pos C.signal_pos (zero_lt_one.trans C.growth_gt_one)).not_ge h1
  let r := ‖u.representative‖⁻¹
  have hr : 0 < r := inv_pos.mpr (BaireInput.representative_norm_pos hn)
  let y := fun j => (physicalEssentialSup Ω (mappedRitz hd k (M j) u.normalize.sobolev)).toReal
  have hgr (j : ℕ) (hj : 1 ≤ j) : r*C.signal*C.growth^j ≤ 2*(width j : ℝ)^2*y j := by
    have h := hg j hj
    rw [← op_norm] at h
    unfold y
    rw [← op_norm,BaireInput.normalize,map_smul,norm_smul,Real.norm_of_nonneg hr.le]
    change _ ≤ _ * (r * _)
    linarith only [mul_le_mul_of_nonneg_left h hr.le]
  have hex := fun {b : ℝ} (hb : 1 < b) (hbg : b < C.growth) =>
    exponential (mul_pos hr C.signal_pos) hgr hb hbg
  refine ⟨u.normalize,fun z => mul_nonneg hr.le (hu z),?_,u.normalize_unit hn,
    fun _ hb hbg => hex hb hbg,?_⟩
  · apply closure_minimal _ C.compact.isClosed
    intro z hz
    exact hs (subset_tsupport _ (fun h => hz (mul_eq_zero_of_right r h)))
  obtain ⟨b,hb,hbg⟩ := exists_between C.growth_gt_one
  apply powers F.logConstant_pos hb (hex hb hbg)
  intro j hj
  have h := F.linearLog j hj
  rw [he] at h
  exact h

end RitzPk.AffineInterior.Selection
