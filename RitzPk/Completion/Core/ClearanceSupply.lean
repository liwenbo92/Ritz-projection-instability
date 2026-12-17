import RitzPk.Completion.Core.ClearanceCompletions
import RitzPk.Completion.Core.AffineSelection

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzPk.Completion.Geometry Set Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure ClearanceSupplyData (Q : DyadicClearanceHierarchy Ω) (k : ℕ) where
  K : Set (E d)
  compact : IsCompact K
  inAmbient : K ⊆ (Ω : Set (E d))
  start : ℕ
  (a b rho B c gamma reaction shape energy : ℝ)
  a_pos : 0 < a
  a_le_one : a ≤ 1
  b_pos : 0 < b
  rho_pos : 0 < rho
  rho_lt_one : rho < 1
  B_nonneg : 0 ≤ B
  c_pos : 0 < c
  gamma_gt_one : 1 < gamma
  reaction_pos : 0 < reaction
  shape_pos : 0 < shape
  energy_nonneg : 0 ≤ energy
  complete : ∀ m, start ≤ m → ∀ J : ℕ,
    AffineCompletion (Q.domain m) (Q.domain_bounded m) k K (c*gamma^J) reaction shape
  minmax : ∀ m (hm : start ≤ m) J,
    let M := (complete m hm J).mesh
    M.minDiameter ≤ M.maxDiameter ∧ a*Q.scale m*rho^J ≤ M.minDiameter ∧
      M.maxDiameter ≤ b*Q.scale m
  sourceEnergy : 3 ≤ d → ∀ m (hm : start ≤ m) J,
    ‖H01_gradient (Q.domain m) (H01_test _ (complete m hm J).certificate.input)‖^2 ≤
      energy^2*Q.scale m*B^J
  boundaryContact : ∀ m (hm : start ≤ m) J,
    topCellBoundaryContactFaces d (Q.domain m : Set (E d)) (complete m hm J).mesh.complex =
      topCellBoundaryContactFaces d (Q.domain m : Set (E d)) (Q.mesh m).complex

namespace ClearanceSupplyData
variable {Q : DyadicClearanceHierarchy Ω} {k : ℕ} (P : ClearanceSupplyData Q k)

def constants : StructuralConstants d Ω where
  support := P.K
  compact := P.compact
  inside := P.inAmbient
  signal := P.c/P.reaction
  growth := P.gamma
  shape := P.shape
  sourceEnergy := P.energy
  signal_pos := div_pos P.c_pos P.reaction_pos
  growth_gt_one := P.gamma_gt_one
  shape_pos := P.shape_pos
  sourceEnergy_nonneg := P.energy_nonneg

/-- A retained boundary-contact cell gives a depth-independent lower
bound on the ACTUAL final maximum. The inserted minimum is not used as
a surrogate for that maximum, and vertex-only contact is included. -/
theorem completed_maximum_lower (m : ℕ) (hm : P.start ≤ m) (J : ℕ) :
    Q.a*Q.scale m ≤ (P.complete m hm J).mesh.maxDiameter := by
  let N := (P.complete m hm J).mesh
  have hlower {s : simplicialTopCells N.complex}
      (hs : (simplicialTopCellHull N.complex s ∩
        frontier (Q.domain m : Set (E d))).Nonempty) :
      Q.a*Q.scale m ≤ Metric.diam (simplicialTopCellHull N.complex s) := by
    have hsN : s.val ∈ topCellBoundaryContactFaces d (Q.domain m : Set (E d)) N.complex :=
      ⟨⟨s.property.1, hs⟩, s.property.2⟩
    rw [P.boundaryContact m hm J] at hsN
    exact ((Q.mesh_bounds m).1 ⟨s.val, hsN.1.1, hsN.2⟩).1
  obtain ⟨x, hx⟩ := Q.domain_frontier_nonempty m
  obtain ⟨s, hs⟩ := N.exists_top_cell_of_closure (frontier_subset_closure hx)
  exact (hlower ⟨x, hs, hx⟩).trans
    ((N.maxDiameter_isGreatest (Q.domain_nonempty m)).2 ⟨s, rfl⟩)

end ClearanceSupplyData

namespace EnclosedSeed
variable {n k : ℕ} (S : EnclosedSeed (n+1) k) (hk : 0 < k) (I : S.CanonicalInputs hk)

include I in
/-- The construction retains the literal fixed-skip scale and never
adds a completed supply as a premise of the seed-to-domain construction. -/
theorem canonical_clearance_supply (hd : 2 ≤ n+1)
    (Ω : TopologicalSpace.Opens (E (n+1))) (Q : DyadicClearanceHierarchy Ω) :
    Nonempty (ClearanceSupplyData Q k) := by
  obtain ⟨K, start, η, a, b, κ, C, hK, hKΩ, hη, ha, ha1, hb, hκ, hcomplete⟩ :=
    S.canonical_clearance_completions hk I hd Ω Q
  let complete : ∀ m, start ≤ m → ∀ J,
      AffineCompletion (Q.domain m) (Q.domain_bounded m)
        k K (I.signal*I.growth^J) I.reaction κ :=
    fun m hm J => ((hcomplete m hm).2 J).choose
  refine ⟨{
    K := K
    compact := hK
    inAmbient := hKΩ
    start := start
    a := AffineInsertionScale.minConstant a I.ratio I.intercept
    b := b
    rho := AffineInsertionScale.ratio I.ratio I.slope
    B := AffineInsertionScale.energyBase I.ratio I.slope
    c := I.signal
    gamma := I.growth
    reaction := I.reaction
    shape := κ
    energy := AffineInsertionScale.energyConstant η C I.ratio I.intercept (n+1)
    a_pos := AffineInsertionScale.minConstant_pos I.intercept ha I.ratio_pos
    a_le_one := AffineInsertionScale.minConstant_le_one I.intercept ha.le ha1
      I.ratio_pos.le I.ratio_lt_one.le
    b_pos := hb
    rho_pos := AffineInsertionScale.ratio_pos I.slope I.ratio_pos
    rho_lt_one := AffineInsertionScale.ratio_lt_one I.ratio_pos I.ratio_lt_one I.slope_pos
    B_nonneg := AffineInsertionScale.energyBase_nonneg I.slope I.ratio_pos.le
    c_pos := I.signal_pos
    gamma_gt_one := I.growth_gt_one
    reaction_pos := I.reaction_pos
    shape_pos := hκ
    energy_nonneg := AffineInsertionScale.energyConstant_nonneg C I.ratio
      I.intercept (n+1) hη.le
    complete := complete
    minmax := ?_
    sourceEnergy := ?_
    boundaryContact := ?_
  }⟩
  · intro m hm J
    have hp := ((hcomplete m hm).2 J).choose_spec
    refine ⟨hp.1, ?_, hp.2.2.1⟩
    change AffineInsertionScale.minConstant a I.ratio I.intercept *
      dyadic (Q.level m) * (AffineInsertionScale.ratio I.ratio I.slope)^J ≤ _
    rw [AffineInsertionScale.min_identity]
    exact hp.2.1
  · intro hd3 m hm J
    have hp := ((hcomplete m hm).2 J).choose_spec
    exact hp.2.2.2.1.trans
      (AffineInsertionScale.energy_bound C I.intercept I.slope (n+1) (Q.level m) J
        hη.le I.ratio_pos.le hd3)
  · intro m hm J
    exact ((hcomplete m hm).2 J).choose_spec.2.2.2.2

end EnclosedSeed
end RitzPk.Completion
