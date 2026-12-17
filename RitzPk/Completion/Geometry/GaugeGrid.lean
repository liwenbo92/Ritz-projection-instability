import RitzPk.Completion.Geometry.GridInterpolation
import RitzPk.Completion.Geometry.GaugeLevel

/-!
# The fixed inner reference mesh for the smooth gauge

The error is global. Affine representatives are taken on every
closed reference simplex, including the cut boundary. Neither a
quantitative vertex separation nor a family of reference meshes
with uniform shape control is part of the construction.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.P18.GaugeLevel
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open scoped NNReal

variable {d : ℕ} [NeZero d] {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}
  (B : GaugeLevel A)
local notation "Grid" => _root_.Geometry.SimplicialComplex ℝ (E d)

/-- The strict upward shift rules out every exterior zero, even at
the boundary of the enclosing grid. Any positive tolerance works. -/
theorem exists_grid_approximation (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ (R : Grid) (b : AffineBasis (Fin (d+1)) ℝ (E d)) (p : E d → ℝ),
      R.faces.Finite ∧ R.space = affineBasisHull b ∧ (Ω : Set (E d)) ⊆ interior R.space ∧
      Continuous p ∧ GridAffine R p ∧ (∀ z ∈ R.vertices, p z ≠ 0) ∧
      (∀ x, x ∉ R.space → 0 < p x) ∧
      (∀ x, 0 < p x - B.g x ∧ |p x - B.g x| ≤ (ε:ℝ)) ∧
      LipschitzWith ε (fun x => p x - B.g x) := by
  obtain ⟨b,hb⟩ := exists_simplex_enclosing_bounded (Ω : Set (E d)) hΩ
  have h₂ : ContDiff ℝ 2 B.g :=
    B.smooth.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  obtain ⟨m,p,hc,ha,hnz,he,hl⟩ := GridInterpolation.shifted b B.g h₂ ε hε
  let R := enclosingDyadicGrid b m
  have hin : (Ω : Set (E d)) ⊆ interior R.space := by
    rw [show R.space = affineBasisHull b from enclosingDyadicGrid_space b m]
    exact hb
  refine ⟨R,b,p,enclosingDyadicGrid_finite b m,enclosingDyadicGrid_space b m,
    hin,hc,ha,hnz,?_,he,hl⟩
  intro x hx
  have hfx : 0 ≤ A.f x :=
    le_of_not_gt (fun h => hx (interior_subset (hin ((A.inside x).mpr h))))
  linarith only [hfx,(B.offset x).1,mul_pos A.c_pos B.time_pos,(he x).1]

/-- A version ready for compact-cell extensions of a level correction.
Global derivative estimates for p are unnecessary across the interfaces. -/
theorem exists_affine_reference (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ (p : E d → ℝ) (hc : Continuous p) (M : BoundaryFittedMesh (negativeOpen p hc)),
      GridAffine M.complex p ∧ (∀ x, 0 < p x - B.g x ∧ |p x - B.g x| ≤ (ε:ℝ)) ∧
      LipschitzWith ε (fun x => p x - B.g x) ∧
      closure (negativeOpen p hc : Set (E d)) = {x | p x ≤ 0} ∧
      frontier (negativeOpen p hc : Set (E d)) = {x | p x = 0} ∧
      interior (closure (negativeOpen p hc : Set (E d))) = (negativeOpen p hc : Set (E d)) := by
  obtain ⟨R,b,p,hR,hspace,_,hc,ha,hnz,hpos,he,hl⟩ := B.exists_grid_approximation hΩ ε hε
  obtain ⟨M,hparent⟩ := exists_grid_cut_reference R hR b hspace p hc ha hnz hpos
  refine ⟨p,hc,M,?_,he,hl,negativeOpen_geometry R hR b hspace p hc ha hnz hpos⟩
  intro s
  obtain ⟨t,ht⟩ := hparent s
  obtain ⟨a,hp⟩ := ha t
  exact ⟨a,hp.mono ht⟩

end RitzPk.Completion.Geometry.P18.GaugeLevel
