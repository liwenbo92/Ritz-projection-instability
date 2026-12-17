import RitzPk.CopiesV9Literal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.PlanarV5.Copies
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric InnerProductSpace
open scoped Classical ENNReal Topology Distributions ContDiff
local notation "V" => E 2
open Completion
variable {Ω : TopologicalSpace.Opens V} {G : PhysicalFrameGeometry 2}

open Completion.Planar
theorem seed :
    ∃ (S : EnclosedSeed 2 1) (I : S.CanonicalInputs (by decide))
      (φ : TestFunction S.geometry.parent ℝ ⊤) (i : Fin S.geometry.count),
      S.geometry.count = 2 ∧ (∀ u, S.frozen.β u = 1) ∧
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∃ x, φ x = 1) ∧
      tsupport (φ : V → ℝ) ⊆ (S.geometry.frame : Set V) ∧
      (∀ J, (I.input J).w = all φ J) ∧
      (S.geometry.child i).ratio < 1/2 ∧
      ∀ u, (S.geometry.child i).ratio ≤ (S.geometry.child u).ratio := by
  obtain ⟨alpha,p,R,hex⟩ := positiveExpandingMember_exists 1 (by decide)
  let S := enclosedOfExpanding R (by decide : 0 < 1) hex
  have hs : ∀ i, S.frozen.β i = 1 := by
    intro i
    change R.signs 1 i = 1
    norm_num [PhysicalModel.signs]
  obtain ⟨z⟩ := S.canonicalExpanding (by decide)
  obtain ⟨φ,hf,hφ,hx,hz⟩ := S.stationary_pair_detector (by decide) (by decide) z
  obtain ⟨I,hi⟩ := S.literal_inputs (by decide) (by decide) z φ hf hφ hx hz hs
  obtain ⟨τ,i,_,_,he,hm⟩ := R.geometry.child_ratio_minimum
  have hsum : (R.geometry.child (R.childIndex 0)).ratio + (R.geometry.child (R.childIndex 1)).ratio < 1 := by
    rw [R.central_ratio,R.receiver_ratio]
    exact (RitzPk.PlanarGeometry.ratio_sum_lt_one alpha p.u p.eta p.zeta p.epsilon
      R.positive.alpha_pos (by linarith [R.positive.alpha_lt])
      R.positive.u_pos R.positive.u_lt R.positive.eta_pos
      (by linarith [R.positive.eta_lt]) R.positive.zeta_pos R.positive.zeta_lt
      R.positive.epsilon_pos R.positive.epsilon_lt).2.2

  have hc : R.geometry.count = 2 := by simpa using (Fintype.card_congr R.childIndex).symm
  refine ⟨S,I,φ,i,hc,hs,hφ,hx,hf,hi,?_,fun u => he.le.trans (hm u)⟩
  change (R.geometry.child i).ratio < _
  linarith only [hsum,he,hm (R.childIndex 0),hm (R.childIndex 1)]

end RitzPk.PlanarV5.Copies
end
