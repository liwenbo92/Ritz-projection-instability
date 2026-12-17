import RitzMain.Realization.UniformAffineNodalDeformation

/-! A single physical grid displacement with bounds independent of its cell count. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Geometry
open Set Metric RitzMain.Analysis.Sobolev
open AffineInterpolation
open scoped NNReal

variable {d : ℕ}

def vectorCellNodalAffine (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (v : E d → E d) (s : simplicialTopCells R) : E d →ᵃ[ℝ] E d :=
  nodal (physicalTopCellBasis R s) (v ∘ physicalTopCellBasis R s)

def vectorNodalInterpolant (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (v : E d → E d) (z : E d) : E d := by
  classical
  exact if h : ∃ s : simplicialTopCells R, z ∈ simplicialTopCellHull R s then
    vectorCellNodalAffine R v h.choose z
  else 0

theorem vectorNodalInterpolant_on_cell (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (v : E d → E d) (s : simplicialTopCells R) :
    EqOn (vectorNodalInterpolant R v) (vectorCellNodalAffine R v s) (simplicialTopCellHull R s) := by
  classical
  intro z hz
  unfold vectorNodalInterpolant
  split_ifs with h
  · have he := nodal_eq_on_shared_vertices_hull (physicalTopCellBasis R h.choose)
      (physicalTopCellBasis R s) v
    rw [range_physicalTopCellBasis, range_physicalTopCellBasis] at he
    apply he
    rw [← R.convexHull_inter_convexHull h.choose.property.1 s.property.1]
    exact ⟨h.choose_spec, hz⟩
  · exact (h ⟨s, hz⟩).elim

theorem vectorNodalInterpolant_at_vertex (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (v : E d → E d) (s : simplicialTopCells R) {z : E d} (hz : z ∈ s.val) :
    vectorNodalInterpolant R v z = v z := by
  have hHull : z ∈ simplicialTopCellHull R s :=
    subset_convexHull ℝ (s.val : Set (E d)) hz
  rw [vectorNodalInterpolant_on_cell R v s hHull]
  have hVertex : z ∈ range (physicalTopCellBasis R s) := by
    rw [range_physicalTopCellBasis]
    exact hz
  obtain ⟨i, rfl⟩ := hVertex
  exact nodal_vertex _ _ i

theorem vectorNodalInterpolant_zero_outside (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (v : E d → E d) (U : Set (E d))
    (hU : ∀ (s : simplicialTopCells R) (z : E d), z ∈ s.val → v z ≠ 0 →
      simplicialTopCellHull R s ⊆ U) :
    EqOn (vectorNodalInterpolant R v) 0 Uᶜ := by
  classical
  intro z hz
  unfold vectorNodalInterpolant
  split_ifs with h
  · have hv (i : Fin (d + 1)) : v (physicalTopCellBasis R h.choose i) = 0 := by
      by_contra hne
      have hmem : physicalTopCellBasis R h.choose i ∈ h.choose.val := by
        rw [← Finset.mem_coe, ← range_physicalTopCellBasis]
        exact mem_range_self i
      exact hz (hU _ _ hmem hne h.choose_spec)
    simp [vectorCellNodalAffine, hv]
  · rfl

theorem vectorNodalInterpolant_norm_le (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (v : E d → E d) {A : ℝ} (hA : 0 ≤ A) (hV : ∀ z, ‖v z‖ ≤ A) (z : E d) :
    ‖vectorNodalInterpolant R v z‖ ≤ A := by
  classical
  unfold vectorNodalInterpolant
  split_ifs with h
  · apply nodal_norm_le _ _ ?_ (fun i => hV _)
    rw [range_physicalTopCellBasis]
    exact h.choose_spec
  · simpa only [norm_zero] using hA

theorem vectorNodalInterpolant_uniform_lipschitz
    (U : TopologicalSpace.Opens (E d))
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (U : Set (E d))) (v : E d → E d)
    {A r : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hV : ∀ z, ‖v z‖ ≤ A)
    (hBall : ∀ s : simplicialTopCells R, ∃ z, closedBall z r ⊆ simplicialTopCellHull R s)
    (hSupport : ∀ (s : simplicialTopCells R) (z : E d), z ∈ s.val → v z ≠ 0 →
      simplicialTopCellHull R s ⊆ (U : Set (E d))) {K : ℝ≥0} (hK : 2 * A / r ≤ K) :
    LipschitzWith K (vectorNodalInterpolant R v) := by
  classical
  letI : Fintype (simplicialTopCells R) := (simplicialTopCells_finite R hfinite).fintype
  let S := ⋃ s : simplicialTopCells R, simplicialTopCellHull R s
  have hS := locallyFinite_of_finite (simplicialTopCellHull R)
  have hClosed : IsClosed S := hS.isClosed_iUnion (fun s => (simplicialTopCellHull_isCompact R s).isClosed)
  have hCont : ContinuousOn (vectorNodalInterpolant R v) S :=
    hS.continuousOn_iUnion (fun s => (simplicialTopCellHull_isCompact R s).isClosed)
      (fun s => (vectorCellNodalAffine R v s).continuous_of_finiteDimensional.continuousOn.congr
        (vectorNodalInterpolant_on_cell R v s))
  have hComp : ContinuousOn (vectorNodalInterpolant R v) ((U : Set (E d))ᶜ) :=
    continuousOn_const.congr (vectorNodalInterpolant_zero_outside R v U hSupport)
  have hCover : S ∪ (U : Set (E d))ᶜ = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z ∈ (U : Set (E d))
    · exact Or.inl (simplicialTopCellHull_cover U R hfinite hspace hz)
    · exact Or.inr hz
  have hC : Continuous (vectorNodalInterpolant R v) := by
    rw [← continuousOn_univ, ← hCover, continuousOn_union_iff_of_isClosed hClosed U.isOpen.isClosed_compl]
    exact ⟨hCont, hComp⟩
  let a : Option (simplicialTopCells R) → E d → E d
    | none => 0
    | some s => vectorCellNodalAffine R v s
  have ha (i : Option (simplicialTopCells R)) : LipschitzWith K (a i) := by
    cases i with
    | none => exact LipschitzWith.const' _
    | some s =>
      obtain ⟨z, hz⟩ := hBall s
      have hBall' : closedBall z r ⊆ convexHull ℝ (range (physicalTopCellBasis R s)) := by
        rwa [range_physicalTopCellBasis]
      have hDer := nodalDerivative_le_of_closedBall (physicalTopCellBasis R s)
        (v ∘ physicalTopCellBasis R s) hr hA hBall' (fun _ => hV _)
      exact continuousAffine_lipschitzWith_of_norm_le
        (nodalContinuous (physicalTopCellBasis R s) (v ∘ physicalTopCellBasis R s))
        (hDer.trans hK)
  apply lipschitzOnWith_univ.mp (finiteMetricSelection_lipschitzOn_convex
    (convex_univ : Convex ℝ (univ : Set (E d))) hC.continuousOn ha ?_)
  intro z _
  unfold vectorNodalInterpolant
  split_ifs with h
  · exact ⟨some h.choose, rfl⟩
  · exact ⟨none, rfl⟩

end RitzMain.Geometry
