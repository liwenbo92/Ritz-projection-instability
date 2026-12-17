import RitzMain.Realization.CappedFiniteSelectionLipschitz
import RitzMain.Realization.CompactLipschitzH01
import RitzMain.Analysis.SimplicialAffineP1
import RitzMain.Geometry.AffineInterpolation

/-! Forward nodal interpolation in an actual finite physical simplicial complex. -/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open Set MeasureTheory
open scoped NNReal
open RitzMain.Geometry.AffineInterpolation (nodal nodal_vertex nodal_eq_on_shared_vertices_hull)

variable {d : ℕ}
variable (R : _root_.Geometry.SimplicialComplex ℝ (E d))

def physicalTopCellBasis (s : simplicialTopCells R) : AffineBasis (Fin (d + 1)) ℝ (E d) := by
  let e : Fin (d + 1) ≃ ↥s.val :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using s.property.2)).symm
  let p : Fin (d + 1) → E d := fun i => e i
  have hi : AffineIndependent ℝ p := (R.indep s.property.1).comp_embedding e.toEmbedding
  exact ⟨p, hi, hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])⟩

theorem range_physicalTopCellBasis (s : simplicialTopCells R) :
    range (physicalTopCellBasis R s) = (s.val : Set (E d)) := by
  unfold physicalTopCellBasis
  let e : Fin (d + 1) ≃ ↥s.val :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using s.property.2)).symm
  change range (fun i => (e i : E d)) = (s.val : Set (E d))
  rw [← show ((↑) : ↥s.val → E d) ∘ e = (fun i => (e i : E d)) from rfl,
    range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]

def physicalCellNodalAffine (v : E d → ℝ) (s : simplicialTopCells R) : E d →ᵃ[ℝ] ℝ :=
  nodal (physicalTopCellBasis R s) (v ∘ physicalTopCellBasis R s)

theorem physicalCellNodalAffine_at_vertex (v : E d → ℝ) (s : simplicialTopCells R)
    {z : E d} (hz : z ∈ s.val) :
    physicalCellNodalAffine R v s z = v z := by
  have h : z ∈ range (physicalTopCellBasis R s) := by
    rw [range_physicalTopCellBasis]; exact hz
  obtain ⟨i, rfl⟩ := h
  exact nodal_vertex _ _ i

def physicalNodalInterpolant (v : E d → ℝ) (z : E d) : ℝ := by
  classical
  exact if h : ∃ s : simplicialTopCells R, z ∈ simplicialTopCellHull R s then
    physicalCellNodalAffine R v h.choose z
  else 0

theorem physicalNodalInterpolant_on_cell (v : E d → ℝ) (s : simplicialTopCells R) :
    EqOn (physicalNodalInterpolant R v) (physicalCellNodalAffine R v s)
      (simplicialTopCellHull R s) := by
  classical
  intro z hz
  unfold physicalNodalInterpolant
  split_ifs with h
  · have he := nodal_eq_on_shared_vertices_hull (physicalTopCellBasis R h.choose)
      (physicalTopCellBasis R s) v
    rw [range_physicalTopCellBasis, range_physicalTopCellBasis] at he
    apply he
    rw [← R.convexHull_inter_convexHull h.choose.property.1 s.property.1]
    exact ⟨h.choose_spec, hz⟩
  · exact (h ⟨s, hz⟩).elim

theorem physicalNodalInterpolant_zero_outside (v : E d → ℝ) (K : Set (E d))
    (hK : ∀ (s : simplicialTopCells R) (z : E d), z ∈ s.val → v z ≠ 0 →
      simplicialTopCellHull R s ⊆ K) :
    EqOn (physicalNodalInterpolant R v) 0 Kᶜ := by
  classical
  intro z hz
  unfold physicalNodalInterpolant
  split_ifs with h
  · have hv (i : Fin (d + 1)) : v (physicalTopCellBasis R h.choose i) = 0 := by
      by_contra hne
      have hmem : physicalTopCellBasis R h.choose i ∈ h.choose.val := by
        rw [← Finset.mem_coe, ← range_physicalTopCellBasis]
        exact mem_range_self i
      exact hz (hK _ _ hmem hne h.choose_spec)
    simp [physicalCellNodalAffine, hv]
  · rfl

theorem physicalNodalInterpolant_lipschitz
    (Ω : TopologicalSpace.Opens (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (v : E d → ℝ) {K : Set (E d)}
    (hKΩ : K ⊆ (Ω : Set (E d)))
    (hK : ∀ (s : simplicialTopCells R) (z : E d), z ∈ s.val → v z ≠ 0 →
      simplicialTopCellHull R s ⊆ K) :
    ∃ C : ℝ≥0, LipschitzWith C (physicalNodalInterpolant R v) := by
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
    continuousOn_const.congr ((physicalNodalInterpolant_zero_outside R v K hK).mono
      (compl_subset_compl.mpr hKΩ))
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

theorem exists_simplicialFullP1_nodalInterpolant
    (Ω : TopologicalSpace.Opens (E d)) (hfinite : R.faces.Finite)
    (hspace : R.space = closure (Ω : Set (E d))) (v : E d → ℝ) {K : Set (E d)}
    (hcompact : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d)))
    (hK : ∀ (s : simplicialTopCells R) (z : E d), z ∈ s.val → v z ≠ 0 →
      simplicialTopCellHull R s ⊆ K) :
    ∃ u : simplicialFullP1 Ω R, (H01_value Ω (u : H01 Ω) : E d → ℝ) =ᵐ[volume]
      physicalNodalInterpolant R v := by
  obtain ⟨C, hC⟩ := physicalNodalInterpolant_lipschitz R Ω hfinite hspace v hKΩ hK
  have hs : tsupport (physicalNodalInterpolant R v) ⊆ K := by
    apply closure_minimal _ hcompact.isClosed
    intro z hz
    by_contra h
    exact hz (physicalNodalInterpolant_zero_outside R v K hK h)
  have hcs : HasCompactSupport (physicalNodalInterpolant R v) :=
    hcompact.of_isClosed_subset isClosed_closure hs
  obtain ⟨u, hu, _hg⟩ := exists_H01_of_compactLipschitz hC hcs Ω (hs.trans hKΩ)
  have hP : u ∈ simplicialFullP1 Ω R := by
    apply (mem_simplicialFullP1_iff Ω R u).mpr
    intro s hface hcard
    let S : simplicialTopCells R := ⟨s, hface, hcard⟩
    refine ⟨physicalCellNodalAffine R v S, ?_⟩
    refine (hu.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_
    exact (ae_restrict_iff' (simplicialTopCellHull_measurableSet R S)).mpr
      (Filter.Eventually.of_forall (fun z hz => physicalNodalInterpolant_on_cell R v S hz))
  exact ⟨⟨u, hP⟩, hu⟩

end RitzMain.Analysis.Sobolev
