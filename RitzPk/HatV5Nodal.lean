import RitzPk.Compatibility.SimplicialPkRitz
import RitzMain.Realization.PhysicalNodalGluing
import RitzPk.CornerV5Ritz
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter
open scoped Classical NNReal ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

variable (M : BoundaryFittedMesh Ω)

theorem boundary_zero (v : E d → ℝ) (hv : ∀ x ∈ frontier (Ω : Set (E d)), v x = 0) :
    ∀ x ∉ Ω, physicalNodalInterpolant M.complex v x = 0 := by
  intro x hx
  by_cases h : ∃ s : simplicialTopCells M.complex, x ∈ simplicialTopCellHull M.complex s
  · obtain ⟨s,hs⟩ := h
    have hf : x ∈ frontier (Ω : Set (E d)) := by
      rw [frontier,Ω.isOpen.interior_eq,← M.carrier_eq]
      exact ⟨_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨_,s.property.1,hs⟩,hx⟩
    obtain ⟨b,hb,hx',hsub⟩ := M.boundary_fit x hf
    rw [physicalNodalInterpolant_on_cell _ v s hs]
    have he : x ∈ convexHull ℝ ((s.val : Set (E d)) ∩ (b : Set (E d))) := by
      rw [← M.complex.convexHull_inter_convexHull s.property.1 hb]
      exact ⟨hs,hx'⟩
    refine convexHull_min ?_ ((convex_singleton (0:ℝ)).affine_preimage
      (physicalCellNodalAffine M.complex v s)) he
    intro y hy
    exact (physicalCellNodalAffine_at_vertex _ _ _ hy.1).trans
      (hv y (hsub (subset_convexHull ℝ _ hy.2)))
  · simp [physicalNodalInterpolant,h]

/-- The finite affine selection argument with a zero trace on the fitted boundary. -/
theorem nodal_lip (v : E d → ℝ) (hv : ∀ x ∈ frontier (Ω : Set (E d)), v x = 0) :
    ∃ C : ℝ≥0, LipschitzWith C (physicalNodalInterpolant M.complex v) := by
  let R := M.complex
  have hfinite := M.finite_faces
  have hspace := M.carrier_eq
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  let U := ⋃ s : simplicialTopCells R, simplicialTopCellHull R s
  have hU := locallyFinite_of_finite (simplicialTopCellHull R)
  have hcl : IsClosed U := hU.isClosed_iUnion (fun s => (simplicialTopCellHull_isCompact R s).isClosed)
  have hcontU : ContinuousOn (physicalNodalInterpolant R v) U :=
    hU.continuousOn_iUnion (fun s => (simplicialTopCellHull_isCompact R s).isClosed)
      (fun s => (physicalCellNodalAffine R v s).continuous_of_finiteDimensional.continuousOn.congr
        (physicalNodalInterpolant_on_cell R v s))
  have hcomp : ContinuousOn (physicalNodalInterpolant R v) ((Ω : Set (E d))ᶜ) :=
    continuousOn_const.congr (fun x hx => boundary_zero M v hv x hx)
  have hcover : U ∪ (Ω : Set (E d))ᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ (Ω : Set (E d))
    · exact Or.inl (simplicialTopCellHull_cover Ω R hfinite hspace hz)
    · exact Or.inr hz
  have hc : Continuous (physicalNodalInterpolant R v) := by
    rw [← continuousOn_univ, ← hcover,
      continuousOn_union_iff_of_isClosed hcl Ω.isOpen.isClosed_compl]
    exact ⟨hcontU, hcomp⟩
  let a : Option (simplicialTopCells R) → E d →ᴬ[ℝ] ℝ
    | none => ⟨AffineMap.const ℝ _ 0, continuous_const⟩
    | some s => ⟨physicalCellNodalAffine R v s,
        (physicalCellNodalAffine R v s).continuous_of_finiteDimensional⟩
  obtain ⟨C, hC⟩ := RitzMain.Geometry.Suspension.finiteAffineSelection_lipschitzOn_convex
    a (convex_univ : Convex ℝ (univ : Set (E d))) hc.continuousOn (by
      intro z _
      unfold physicalNodalInterpolant
      split_ifs with h
      · exact ⟨some h.choose, rfl⟩
      · exact ⟨none, rfl⟩)
  exact ⟨C, lipschitzOnWith_univ.mp hC⟩

end RitzPk.CornerV5
