import RitzPk.RatioV5Energy
import RitzPk.Completion.Core.AffineInsertionSupply
import RitzMain.Realization.AdmissibleRitzBackground
import RitzMain.Realization.PhysicalSectionSimilarity
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace RitzPk.Completion.EnclosedSeed
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set Metric MeasureTheory
variable {n k : ℕ} (S : EnclosedSeed (n+1) k) (hk : 0 < k) (I : S.CanonicalInputs hk)

include I in
theorem collar_lower :
    ∃ a : ℝ, 0 < a ∧ ∀ J : ℕ, ∃ s : simplicialTopCells (I.input J).mesh.complex,
      diam (simplicialTopCellHull (I.input J).mesh.complex s) = a := by
  obtain ⟨x,hx⟩ := bounded_open_frontier_nonempty (by omega : 0 < n+1)
    S.geometry.outer (I.input 0).bounded S.geometry.outer_nonempty
  let s := S.geometry.outerCollarTopCell ⟨x,hx⟩
  refine ⟨_,topCellHull_diameter_pos (by omega) _ s,?_⟩
  intro J
  rw [I.actualMesh]
  exact ⟨S.geometry.completedSumIndex _ (.inr s),
    congrArg diam (S.geometry.completedSumIndex_cell _ (.inr s)).symm⟩

include I in
theorem placed_area :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ J (t : E (n+1)) {r : ℝ} (hr : 0 < r)
      {Ω : TopologicalSpace.Opens (E (n+1))} (N : BoundaryFittedMesh Ω),
      (affinePlacedMesh (I.input J).mesh t hr).complex ≤ N.complex →
      ∀ A : Set (E (n+1)), A ⊆ physicalSectionScale t r '' closure (S.geometry.outer : Set (E (n+1))) →
        volume.real A ≤ D * N.maxDiameter^(n+1) := by
  obtain ⟨a,ha,h⟩ := S.collar_lower hk I
  let K := closure (S.geometry.outer : Set (E (n+1)))
  have hK : IsCompact K := (I.input 0).bounded.isCompact_closure
  refine ⟨volume.real K / a^(n+1),by positivity,?_⟩
  intro J t r hr Ω N hN A hA
  obtain ⟨s,hs⟩ := h J
  have hh := affine_cell_diameter_le_maximum N
    (affineSubmeshTopCell _ N hN (affinePlacedTopCell (I.input J).mesh t hr s))
  rw [affineSubmeshTopCell_hull,affinePlacedTopCell_hull] at hh
  simp only [physicalSectionScale,diam_similarity _ t r hr,hs] at hh
  have hcompact : IsCompact (physicalSectionScale t r '' K) :=
    hK.image (by unfold physicalSectionScale; fun_prop)
  refine (measureReal_mono hA hcompact.measure_lt_top.ne).trans ?_
  rw [volume_real_physicalSectionScale_image t hr hK]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_pos hr ha).le hh (n+1)) (by positivity))
  rw [mul_pow]
  exact le_of_eq (by field_simp)

end RitzPk.Completion.EnclosedSeed
