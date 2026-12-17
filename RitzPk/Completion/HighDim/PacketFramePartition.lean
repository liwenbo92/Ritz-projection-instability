import RitzPk.Completion.HighDim.PacketBoundaryCells
import RitzPk.Completion.HighDim.PacketFrameBoundary
import RitzPk.Completion.HighDim.PacketPolyhedralMesh
import RitzPk.Completion.HighDim.SaturatedCutFaces

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev RitzPk.AffineExpressions RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim.SourceRelative
open scoped Classical

variable {p M : ℕ} (hp : 0 < p) (hlarge : 100*100^p < M)

/-- The inverse of the actual child similarity, as a polynomial affine
map. This uses the Euclidean rotation already present in the child. -/
private def physicalChildInverseAffine (i : Fin (childCount p M)) :
    E (p+2) →ᵃ[ℝ] E (p+2) where
  toFun := (physicalChild hp hlarge i).inv
  linear := (physicalChild hp hlarge i).ratio⁻¹ •
    (physicalChild hp hlarge i).rotation.symm.toLinearEquiv.toLinearMap
  map_vadd' x v := by
    let F := physicalChild hp hlarge i
    change F.rotation.symm (F.ratio⁻¹ • (v+x-F.translation))=
      F.ratio⁻¹ • F.rotation.symm v+F.rotation.symm (F.ratio⁻¹ • (x-F.translation))
    rw [show v+x-F.translation=v+(x-F.translation) by abel,smul_add,map_add,map_smul]

def childProductInverseAffine (i : Fin (childCount p M)) :
    Ambient p →ᵃ[ℝ] Ambient p :=
  (coordLinearEquiv p).toAffineMap.comp
    ((physicalChildInverseAffine hp hlarge i).comp (coordLinearEquiv p).symm.toAffineMap)

@[simp] theorem childProductInverseAffine_apply (i : Fin (childCount p M)) (x : Ambient p) :
    childProductInverseAffine hp hlarge i x=(childProduct hp hlarge i).symm x := rfl

abbrev PacketBoundaryPlaneIndex (p : ℕ) := OuterPlaneIndex p ⊕ MouthPlaneIndex p
abbrev PacketChildPlaneIndex (p M : ℕ) := Fin (childCount p M) × PacketBoundaryPlaneIndex p

def packetBoundaryForm (p M : ℕ) : PacketBoundaryPlaneIndex p → Form (Ambient p)
  | Sum.inl o => ⟨outerPlane p o,-outerLevel p M o⟩
  | Sum.inr m => ⟨mouthPlane p m,-mouthLevel p m⟩

def packetChildBoundaryForm (i : PacketChildPlaneIndex p M) : Form (Ambient p) :=
  pullbackForm (childProductInverseAffine hp hlarge i.1) (packetBoundaryForm p M i.2)

theorem packetChildBoundaryForm_eval (i : PacketChildPlaneIndex p M) (x : Ambient p) :
    (packetChildBoundaryForm hp hlarge i).eval x=
      (packetBoundaryForm p M i.2).eval ((childProduct hp hlarge i.1).symm x) := by
  rw [packetChildBoundaryForm,pullbackForm_eval,childProductInverseAffine_apply]

def packetFrameCutTests : Finset (Form (Ambient p) × Form (Ambient p)) :=
  Finset.univ.image (fun i : PacketChildPlaneIndex p M =>
    (packetChildBoundaryForm hp hlarge i,zeroForm))

theorem packetFrameCutTests_mem (i : PacketChildPlaneIndex p M) :
    (packetChildBoundaryForm hp hlarge i,zeroForm) ∈ packetFrameCutTests hp hlarge :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

/-- The actual open root is the strict outer box with at least one
strictly violated closed-notch inequality. The mouth is not capped at the
last outer coordinate, and the removed notch is closed. -/
theorem rootOpen_iff_outer_mouth (p M : ℕ) (x : Ambient p) :
    x ∈ rootOpen p M ↔
      (∀ o, outerPlane p o x < outerLevel p M o) ∧
        ∃ m, mouthLevel p m < mouthPlane p m x := by
  constructor
  · intro hx
    refine ⟨(outerBox_iff_strict_planes p M x).mp ⟨hx.1,abs_lt.mpr hx.2.1⟩,?_⟩
    have hn : ¬ ∀ m, mouthPlane p m x ≤ mouthLevel p m := by
      intro hm
      exact hx.2.2 ((mouth_weak_iff_closed_notch p M
        (rootOpen_subset_outerClosedBox p M hx)).mp hm)
    obtain ⟨m,hm⟩ := not_forall.mp hn
    exact ⟨m,lt_of_not_ge hm⟩
  · rintro ⟨ho,m,hm⟩
    have houter := (outerBox_iff_strict_planes p M x).mpr ho
    have hbox : x ∈ outerClosedBox p M := interior_subset (by
      rwa [outerClosedBox_interior])
    refine ⟨houter.1,abs_lt.mp houter.2,?_⟩
    intro hn
    exact not_lt_of_ge ((mouth_weak_iff_closed_notch p M hbox).mpr hn m) hm

theorem not_rootOpen_iff_weak_planes (p M : ℕ) (x : Ambient p) :
    x ∉ rootOpen p M ↔
      (∃ o, outerLevel p M o ≤ outerPlane p o x) ∨
        ∀ m, mouthPlane p m x ≤ mouthLevel p m := by
  constructor
  · intro hx
    by_cases ho : ∀ o, outerPlane p o x < outerLevel p M o
    · right
      intro m
      by_contra hm
      exact hx ((rootOpen_iff_outer_mouth p M x).mpr ⟨ho,m,lt_of_not_ge hm⟩)
    · left
      obtain ⟨o,ho⟩ := not_forall.mp ho
      exact ⟨o,le_of_not_gt ho⟩
  · rintro (⟨o,ho⟩|hm) hx
    · exact not_lt_of_ge ho (((rootOpen_iff_outer_mouth p M x).mp hx).1 o)
    · obtain ⟨_ho,m,hlt⟩ := (rootOpen_iff_outer_mouth p M x).mp hx
      exact not_lt_of_ge (hm m) hlt

theorem mem_openChildProduct_iff (i : Fin (childCount p M)) (x : Ambient p) :
    x ∈ childProduct hp hlarge i '' rootOpen p M ↔
      (childProduct hp hlarge i).symm x ∈ rootOpen p M := by
  constructor
  · rintro ⟨y,hy,rfl⟩
    simpa only [(childProduct hp hlarge i).symm_apply_apply] using hy
  · intro hx
    exact ⟨_,hx,(childProduct hp hlarge i).apply_symm_apply x⟩

/-- Every weak child halfspace true at a closed-frame point is enough
to keep another parent point in that same exact closed frame. This is
proved from the complete root/child inequalities, not assumed as a cell
classification oracle. -/
theorem closed_frame_of_preserved_comparisons {x y : Ambient p}
    (hx : x ∈ closure (packetFrameProduct hp hlarge))
    (hy : y ∈ closure (rootOpen p M))
    (hweak : ∀ q ∈ packetFrameCutTests hp hlarge,
      (q.1.eval x ≤ q.2.eval x → q.1.eval y ≤ q.2.eval y) ∧
      (q.2.eval x ≤ q.1.eval x → q.2.eval y ≤ q.1.eval y)) :
    y ∈ closure (packetFrameProduct hp hlarge) := by
  rw [closure_packetFrameProduct] at hx ⊢
  refine ⟨hy,?_⟩
  intro hychildren
  obtain ⟨i,hyi⟩ := mem_iUnion.mp hychildren
  have hxi : (childProduct hp hlarge i).symm x ∉ rootOpen p M := by
    intro hi
    exact hx.2 (mem_iUnion.mpr ⟨i,(mem_openChildProduct_iff hp hlarge i x).mpr hi⟩)
  have hynot : (childProduct hp hlarge i).symm y ∉ rootOpen p M := by
    apply (not_rootOpen_iff_weak_planes p M _).mpr
    rcases (not_rootOpen_iff_weak_planes p M _).mp hxi with ⟨o,ho⟩|hm
    · left
      refine ⟨o,?_⟩
      let q := packetChildBoundaryForm hp hlarge (i,Sum.inl o)
      have hxq : (zeroForm : Form (Ambient p)).eval x ≤ q.eval x := by
        dsimp only [q]
        rw [zeroForm_eval,packetChildBoundaryForm_eval]
        change 0 ≤ outerPlane p o ((childProduct hp hlarge i).symm x)+(-outerLevel p M o)
        linarith
      have hyq := (hweak (q,zeroForm) (packetFrameCutTests_mem hp hlarge (i,Sum.inl o))).2 hxq
      dsimp only [q] at hyq
      rw [zeroForm_eval,packetChildBoundaryForm_eval] at hyq
      change 0 ≤ outerPlane p o ((childProduct hp hlarge i).symm y)+(-outerLevel p M o) at hyq
      linarith
    · right
      intro m
      let q := packetChildBoundaryForm hp hlarge (i,Sum.inr m)
      have hxq : q.eval x ≤ (zeroForm : Form (Ambient p)).eval x := by
        dsimp only [q]
        rw [zeroForm_eval,packetChildBoundaryForm_eval]
        change mouthPlane p m ((childProduct hp hlarge i).symm x)+(-mouthLevel p m) ≤ 0
        linarith [hm m]
      have hyq := (hweak (q,zeroForm) (packetFrameCutTests_mem hp hlarge (i,Sum.inr m))).1 hxq
      dsimp only [q] at hyq
      rw [zeroForm_eval,packetChildBoundaryForm_eval] at hyq
      change mouthPlane p m ((childProduct hp hlarge i).symm y)+(-mouthLevel p m) ≤ 0 at hyq
      linarith
  exact hynot ((mem_openChildProduct_iff hp hlarge i y).mp hyi)

def packetFrameCells : Set (Set (Ambient p)) :=
  carriedResolvedFaces (notchedCapCells p M) (closure (packetFrameProduct hp hlarge))
    (packetFrameCutTests hp hlarge)

private theorem packetFrameCutCells_poly :
    ∀ P ∈ cutFamily (notchedCapCells p M)
      (fun q : packetFrameCutTests hp hlarge => comparisonLin q.val)
      (fun q : packetFrameCutTests hp hlarge => comparisonLevel q.val),
      ∃ W : Finset (Ambient p), convexHull ℝ (W : Set (Ambient p))=P :=
  fun _ hP => cutFamily_finite_vertex_hull
    (fun _ hQ => notchedCapCells_finite_vertex_hull hp hlarge hQ) hP

theorem packetFrameCells_finite : (packetFrameCells hp hlarge).Finite :=
  (finite_polytopalFaceClosure
    (cutFamily_finite (notchedCapCells p M) (notchedCapCells_finite p M) _ _)
    (packetFrameCutCells_poly hp hlarge)).subset (fun _ hP => hP.1)

theorem packetFrameCells_nonempty {P : Set (Ambient p)}
    (hP : P ∈ packetFrameCells hp hlarge) : P.Nonempty := hP.1.1

theorem packetFrameCells_finite_vertex_hull {P : Set (Ambient p)}
    (hP : P ∈ packetFrameCells hp hlarge) :
    ∃ W : Finset (Ambient p), convexHull ℝ (W : Set (Ambient p))=P :=
  polytopalFaceClosure_finite_vertex_hull (packetFrameCutCells_poly hp hlarge) hP.1

theorem packetFrameCells_inter_isExposed {P Q : Set (Ambient p)}
    (hP : P ∈ packetFrameCells hp hlarge) (hQ : Q ∈ packetFrameCells hp hlarge) :
    IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q) :=
  polytopalFaceClosure_inter_isExposed (packetFrameCutCells_poly hp hlarge)
    (fun _ hS _ hT => cutFamily_inter_isExposed
      (fun _ hA _ hB => notchedCapCells_inter_isExposed p M hA hB) hS hT) hP.1 hQ.1

theorem packetFrameCells_closed_under_subfaces {P Q : Set (Ambient p)}
    (hP : P ∈ packetFrameCells hp hlarge) (hPQ : IsExposed ℝ P Q) (hne : Q.Nonempty) :
    Q ∈ packetFrameCells hp hlarge :=
  ⟨polytopalFaceClosure_closed_under_subfaces (packetFrameCutCells_poly hp hlarge)
      hP.1 hPQ hne,hPQ.subset.trans hP.2⟩

/-- Complete coverage, including every saturated cut and genuine child
boundary. The selected faces come from the same one cap arrangement. -/
theorem sUnion_packetFrameCells :
    ⋃₀ packetFrameCells hp hlarge=closure (packetFrameProduct hp hlarge) := by
  apply Subset.antisymm
  · rintro x ⟨P,hP,hx⟩
    exact hP.2 hx
  · intro x hx
    have hxroot : x ∈ closure (rootOpen p M) := by
      rw [closure_packetFrameProduct] at hx
      exact hx.1
    rw [← sUnion_notchedCapCells hp hlarge] at hxroot
    obtain ⟨P,hP,hxP⟩ := hxroot
    obtain ⟨G,hG,hxG,hGP,hweak⟩ := resolved_face_preserving_weak_comparisons
      (notchedCapCells p M) (packetFrameCutTests hp hlarge) hP hxP
    refine ⟨G,⟨hG,?_⟩,hxG⟩
    intro y hy
    apply closed_frame_of_preserved_comparisons hp hlarge hx
    · rw [← sUnion_notchedCapCells hp hlarge]
      exact ⟨P,hP,hGP hy⟩
    · intro q hq
      exact ⟨fun h => (hweak q hq).1 h y hy,fun h => (hweak q hq).2 h y hy⟩

theorem packetFrameCells_interior :
    interior (⋃₀ packetFrameCells hp hlarge)=packetFrameProduct hp hlarge := by
  rw [sUnion_packetFrameCells,packetFrameProduct_regularOpen]

theorem packet_frame_small_triangulation
    (extra : Finset (Form (Ambient p) × Form (Ambient p)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
      L.space=closure (packetFrameProduct hp hlarge) ∧ L.faces.Finite ∧
      (∀ P ∈ packetFrameCells hp hlarge, (restrictComplex L P).space=P) ∧
      (∀ s ∈ L.faces, ∃ P ∈ packetFrameCells hp hlarge,
        convexHull ℝ (s : Set (Ambient p)) ⊆ P) ∧
      (∀ s ∈ L.faces, ∀ q ∈ extra,
        UniformComparison (convexHull ℝ (s : Set (Ambient p))) q) ∧
      (∀ s ∈ L.faces, ∀ x ∈ convexHull ℝ (s : Set (Ambient p)),
        ∀ y ∈ convexHull ℝ (s : Set (Ambient p)), dist x y < ε) := by
  obtain ⟨L,hspace,hfinite,hsub,hcell,hsign,hsmall⟩ :=
    source_triangulation_arbitrarily_small (packetFrameCells hp hlarge)
      (packetFrameCells_finite hp hlarge) (fun _ hP => packetFrameCells_nonempty hp hlarge hP)
      (fun _ hP => packetFrameCells_finite_vertex_hull hp hlarge hP)
      (fun _ hP _ hQ => packetFrameCells_inter_isExposed hp hlarge hP hQ) extra hε
  exact ⟨L,hspace.trans (sUnion_packetFrameCells hp hlarge),hfinite,hcell,hsub,hsign,hsmall⟩

end RitzPk.PacketPacking
