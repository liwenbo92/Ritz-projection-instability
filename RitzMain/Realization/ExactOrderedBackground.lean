import RitzMain.Realization.PhysicalNodalGluing
import RitzMain.Geometry.GlobalMacroRefinement
import RitzMain.Geometry.FiniteComplexPhysicalShape
import RitzMain.Analysis.BarycentricStiffness

/-! The physical ordered background, including a constructed fixed closed interior macro. -/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Geometry.OrderedRefinement
open Set RitzMain.Analysis.Sobolev

variable {d : ℕ}

def fullFacePhysicalDiamBounds (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (a b : ℝ) : Prop :=
  ∀ s ∈ K.faces, s.card = d + 1 →
    a ≤ Metric.diam (convexHull ℝ (s : Set (E d))) ∧
      Metric.diam (convexHull ℝ (s : Set (E d))) ≤ b

def fullFaceInteriorSubset (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (U : Set (E d)) : Prop :=
  ∀ s ∈ K.faces, s.card = d + 1 → interior (convexHull ℝ (s : Set (E d))) ⊆ U

theorem physicalBasisCellVertices_card (b : AffineBasis (Fin (d + 1)) ℝ (E d)) :
    (basisCellVertices b).card = d + 1 := by
  classical
  letI : DecidableEq (E d) := Classical.decEq _
  unfold basisCellVertices
  rw [Finset.card_image_of_injective _ b.ind.injective, Finset.card_univ, Fintype.card_fin]

theorem physicalTopCellBasis_vertices (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (s : simplicialTopCells K) : basisCellVertices (physicalTopCellBasis K s) = s.val := by
  apply Finset.coe_injective
  rw [coe_basisCellVertices, range_physicalTopCellBasis]

theorem physicalTopCellBasis_inter (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (s t : simplicialTopCells K) :
    convexHull ℝ (range (physicalTopCellBasis K s)) ∩
        convexHull ℝ (range (physicalTopCellBasis K t)) =
      convexHull ℝ (range (physicalTopCellBasis K s) ∩ range (physicalTopCellBasis K t)) := by
  simp only [range_physicalTopCellBasis]
  exact K.convexHull_inter_convexHull s.property.1 t.property.1

def exactOrderedBackground (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hK : K.faces.Finite) (N : ℕ) (hN : 0 < N) :
    _root_.Geometry.SimplicialComplex ℝ (E d) :=
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hK).fintype
  globallyRefinedComplex (physicalTopCellBasis K) (physicalTopCellBasis_inter K) N hN

def exactOrderedMarkedBasis (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hK : K.faces.Finite) (s : simplicialTopCells K) (N : ℕ) (hN : 0 < N) :
    AffineBasis (Fin (d + 1)) ℝ (E d) :=
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hK).fintype
  markedMacroCellBasis (globallyOrderedBases (physicalTopCellBasis K) s) N hN

theorem exactOrderedBackground_space (Ω : TopologicalSpace.Opens (E d))
    (K : _root_.Geometry.SimplicialComplex ℝ (E d)) (hK : K.faces.Finite)
    (hKΩ : K.space = closure (Ω : Set (E d))) (N : ℕ) (hN : 0 < N) :
    (exactOrderedBackground K hK N hN).space = closure (Ω : Set (E d)) := by
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hK).fintype
  unfold exactOrderedBackground
  rw [globallyRefinedComplex_space]
  have hc := RitzMain.Geometry.Collar.finite_complex_space_eq_union_full_faces_of_open_closure
    K hK (Ω : Set (E d)) Ω.isOpen hKΩ
  rw [← hKΩ, hc]
  ext x
  simp only [range_physicalTopCellBasis, mem_iUnion]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s.val, ⟨s.property.1, by simpa only [E, finrank_euclideanSpace_fin] using s.property.2⟩, hs⟩
  · rintro ⟨s, hs, hx⟩
    have hcard : s.card = d + 1 := by simpa only [E, finrank_euclideanSpace_fin] using hs.2
    exact ⟨⟨s, hs.1, hcard⟩, hx⟩

theorem exactOrderedBackground_finite (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hK : K.faces.Finite) (N : ℕ) (hN : 0 < N) :
    (exactOrderedBackground K hK N hN).faces.Finite := by
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hK).fintype
  exact globallyRefinedComplex_finite_faces (physicalTopCellBasis K) (physicalTopCellBasis_inter K) N hN

theorem exactOrderedBackground_fullFaceInterior (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hK : K.faces.Finite) {U : Set (E d)} (hU : fullFaceInteriorSubset K U)
    (N : ℕ) (hN : 0 < N) :
    fullFaceInteriorSubset (exactOrderedBackground K hK N hN) U := by
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hK).fintype
  intro s hs _hc
  obtain ⟨q, hsub⟩ := globallyRefinedComplex_face_subset_macro (physicalTopCellBasis K)
    (physicalTopCellBasis_inter K) N hN s hs
  rw [range_physicalTopCellBasis] at hsub
  exact (interior_mono hsub).trans (hU q.val q.property.1 q.property.2)

theorem exactOrderedMarkedBasis_mem_faces (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hK : K.faces.Finite) (s : simplicialTopCells K) (N : ℕ) (hN : 0 < N) :
    basisCellVertices (exactOrderedMarkedBasis K hK s N hN) ∈
      (exactOrderedBackground K hK N hN).faces := by
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hK).fintype
  exact globallyRefinedComplex_marked_cell_mem_faces (physicalTopCellBasis K)
    (physicalTopCellBasis_inter K) N hN s

theorem exactOrderedMarkedBasis_carrier_subset (K : _root_.Geometry.SimplicialComplex ℝ (E d))
    (hK : K.faces.Finite) (s : simplicialTopCells K) (N : ℕ) (hN : 0 < N) :
    affineBasisHull (exactOrderedMarkedBasis K hK s N hN) ⊆ simplicialTopCellHull K s := by
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hK).fintype
  let b := globallyOrderedBases (physicalTopCellBasis K) s
  change affineBasisHull (markedMacroCellBasis b N hN) ⊆ simplicialTopCellHull K s
  rw [affineBasisHull, markedMacroCellBasis_carrier]
  have hB : convexHull ℝ (range b) = simplicialTopCellHull K s := by
    dsimp only [b]
    rw [globallyOrderedBases_range, range_physicalTopCellBasis]
    rfl
  have hsmall : (N : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  rintro _ ⟨x, hx, rfl⟩
  rw [← hB]
  have hp : b 0 ∈ convexHull ℝ (range b) := subset_convexHull ℝ _ (mem_range_self 0)
  have he : AffineMap.homothety (b 0) (N : ℝ)⁻¹ x =
      (1 - (N : ℝ)⁻¹) • b 0 + (N : ℝ)⁻¹ • x := by
    change (N : ℝ)⁻¹ • (x - b 0) + b 0 = _
    module
  rw [he]
  exact (convex_convexHull ℝ _) hp hx (sub_nonneg.mpr hsmall)
    (inv_nonneg.mpr (Nat.cast_nonneg N)) (sub_add_cancel _ _)

theorem exists_exactOrderedBackground_physical_bounds (hd : 0 < d)
    (K : _root_.Geometry.SimplicialComplex ℝ (E d)) (hK : K.faces.Finite) :
    ∃ a b κ : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧
      ∀ (N : ℕ) (hN : 0 < N),
        fullFacePhysicalDiamBounds (exactOrderedBackground K hK N hN) (a * (N : ℝ)⁻¹) (b * (N : ℝ)⁻¹) ∧
        fullFacePhysicalShapeBound d (exactOrderedBackground K hK N hN) κ := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hK).fintype
  let B := physicalTopCellBasis K
  obtain ⟨a, b, κ, ha, hb, hκ, hBound⟩ := exists_globallyRefinedBases_shape_bounds B
  refine ⟨a, b, κ, ha, hb, hκ, fun N hN => ?_⟩
  have hcell (s : Finset (E d)) (hs : s ∈ (exactOrderedBackground K hK N hN).faces)
      (hcard : s.card = d + 1) :
      ∃ q : simplicialTopCells K × OrderedGridCellLabel d N hN,
        s = basisCellVertices (globallyRefinedBases B N hN q) := by
    obtain ⟨_, i, j, hij⟩ := (globallyRefinedComplex_mem_faces B (physicalTopCellBasis_inter K)
      N hN s).mp hs
    refine ⟨(i,j), Finset.eq_of_subset_of_card_le ?_ ?_⟩
    · rw [← Finset.coe_subset, coe_basisCellVertices]
      exact hij
    · rw [physicalBasisCellVertices_card, hcard]
  refine ⟨?_, ?_⟩
  · intro s hs hc
    obtain ⟨q, rfl⟩ := hcell s hs hc
    rw [coe_basisCellVertices]
    have h := hBound N hN q
    exact ⟨h.2.2.1, h.2.2.2.1⟩
  · intro s hs hc
    obtain ⟨q, rfl⟩ := hcell s hs hc
    rw [coe_basisCellVertices]
    exact (hBound N hN q).2.2.2.2

theorem exists_exactOrdered_resolution_with_interior_cell (hd : 0 < d)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : (Ω : Set (E d)).Nonempty)
    (K : _root_.Geometry.SimplicialComplex ℝ (E d)) (hK : K.faces.Finite)
    (hKΩ : K.space = closure (Ω : Set (E d))) :
    ∃ (N₀ : ℕ) (hN₀ : 0 < N₀) (s₀ : simplicialTopCells (exactOrderedBackground K hK N₀ hN₀)),
      simplicialTopCellHull (exactOrderedBackground K hK N₀ hN₀) s₀ ⊆ (Ω : Set (E d)) := by
  obtain ⟨x, hx⟩ := hΩ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hx)
  obtain ⟨_, b, _, _, hb, _, hbound⟩ := exists_exactOrderedBackground_physical_bounds hd K hK
  obtain ⟨N, hNbig⟩ := exists_nat_gt (b / r)
  have hNposR : 0 < (N : ℝ) := (div_pos hb hr).trans hNbig
  have hN : 0 < N := by exact_mod_cast hNposR
  let K₀ := exactOrderedBackground K hK N hN
  have hfin : K₀.faces.Finite := exactOrderedBackground_finite K hK N hN
  have hs : K₀.space = closure (Ω : Set (E d)) := exactOrderedBackground_space Ω K hK hKΩ N hN
  obtain ⟨s₀, hx₀⟩ := mem_iUnion.mp (simplicialTopCellHull_cover Ω K₀ hfin hs hx)
  have hdiam : Metric.diam (simplicialTopCellHull K₀ s₀) < r := by
    apply ((hbound N hN).1 s₀.val s₀.property.1 s₀.property.2).2.trans_lt
    rw [← div_eq_mul_inv]
    exact (div_lt_iff₀ hNposR).2 (by linarith [(div_lt_iff₀ hr).1 hNbig])
  refine ⟨N, hN, s₀, ?_⟩
  intro y hy
  apply hball
  exact (Metric.dist_le_diam_of_mem (simplicialTopCellHull_isBounded K₀ s₀) hy hx₀).trans_lt hdiam

end RitzMain.Geometry.OrderedRefinement
