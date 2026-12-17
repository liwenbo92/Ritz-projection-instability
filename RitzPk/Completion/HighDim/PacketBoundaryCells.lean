import RitzPk.Completion.HighDim.PacketCapPartition

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open RitzPk.Completion.HighDim.SourceRelative
open scoped Classical

abbrev OuterPlaneIndex (p : ℕ) := (Fin (p+1) × Bool) ⊕ Bool

def outerPlane (p : ℕ) : OuterPlaneIndex p → Ambient p →L[ℝ] ℝ
  | Sum.inl jb =>
      if jb.2 then
        (ContinuousLinearMap.proj jb.1).comp (ContinuousLinearMap.fst ℝ (Z p) ℝ)
      else -((ContinuousLinearMap.proj jb.1).comp (ContinuousLinearMap.fst ℝ (Z p) ℝ))
  | Sum.inr b => if b then ContinuousLinearMap.snd ℝ (Z p) ℝ
      else -(ContinuousLinearMap.snd ℝ (Z p) ℝ)

def outerLevel (p M : ℕ) : OuterPlaneIndex p → ℝ
  | Sum.inl jb => parentWidth p M jb.1
  | Sum.inr _ => 2

theorem outerBox_iff_strict_planes (p M : ℕ) (x : Ambient p) :
    x ∈ outerBox p M ↔ ∀ i, outerPlane p i x < outerLevel p M i := by
  constructor
  · intro hx i
    rcases i with ⟨j,b⟩ | b
    · cases b
      · change -x.1 j < parentWidth p M j
        linarith [(abs_lt.mp (hx.1 j)).1]
      · exact (abs_lt.mp (hx.1 j)).2
    · cases b
      · change -x.2 < 2
        linarith [(abs_lt.mp hx.2).1]
      · exact (abs_lt.mp hx.2).2
  · intro hx
    constructor
    · intro j
      have hl := hx (Sum.inl (j,false))
      have hu := hx (Sum.inl (j,true))
      change -x.1 j < parentWidth p M j at hl
      change x.1 j < parentWidth p M j at hu
      exact abs_lt.mpr ⟨by linarith,hu⟩
    · have hl := hx (Sum.inr false)
      have hu := hx (Sum.inr true)
      change -x.2 < 2 at hl
      change x.2 < 2 at hu
      exact abs_lt.mpr ⟨by linarith,hu⟩

theorem outerClosedBox_planes (p M : ℕ) {x : Ambient p}
    (hx : x ∈ outerClosedBox p M) :
    ∀ i, outerPlane p i x ≤ outerLevel p M i := by
  intro i
  rcases i with ⟨j,b⟩ | b
  · have hj : |x.1 j| ≤ parentWidth p M j := by simpa [rootBox] using hx.1 j
    cases b
    · change -x.1 j ≤ parentWidth p M j
      linarith [(abs_le.mp hj).1]
    · exact (abs_le.mp hj).2
  · cases b
    · change -x.2 ≤ 2
      linarith [hx.2.1]
    · exact hx.2.2

/-- Within the actual closed outer envelope, the weak mouth inequalities
are precisely the full closed notch.  The last-coordinate upper bound four
comes from the envelope and is not added to the open mouth. -/
theorem mouth_weak_iff_closed_notch (p M : ℕ) {x : Ambient p}
    (hx : x ∈ outerClosedBox p M) :
    (∀ i, mouthPlane p i x ≤ mouthLevel p i) ↔
      x.1 ∈ notchFootprint p ∧ x.2 ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro h
    have h0 := h (Sum.inr 0)
    have h1 := h (Sum.inr 1)
    have h2 := h (Sum.inr 2)
    change -x.2 ≤ 0 at h0
    change x.2 ≤ 1 at h1
    change -x.1 (Fin.last p) ≤ -2 at h2
    have hlast : x.1 (Fin.last p) ≤ 4 := by
      have hb := hx.1 (Fin.last p)
      simp only [rootBox,parentWidth,halfWidth_last,add_zero] at hb
      exact (abs_le.mp hb).2
    refine ⟨⟨?_,by linarith,hlast⟩,by linarith,h1⟩
    intro j
    have hl := h (Sum.inl (j,false))
    have hu := h (Sum.inl (j,true))
    change -x.1 j.castSucc ≤ 2 at hl
    change x.1 j.castSucc ≤ 2 at hu
    exact abs_le.mpr ⟨by linarith,hu⟩
  · intro h i
    rcases i with ⟨j,b⟩ | i
    · cases b
      · change -x.1 j.castSucc ≤ 2
        linarith [(abs_le.mp (h.1.1 j)).1]
      · exact (abs_le.mp (h.1.1 j)).2
    · fin_cases i
      · change -x.2 ≤ 0
        linarith [h.2.1]
      · exact h.2.2
      · change -x.1 (Fin.last p) ≤ -2
        linarith [h.1.2.1]

def notchedBoundaryCells (p M : ℕ) : Set (Set (Ambient p)) :=
  {F | F ∈ polytopalFaceClosure (notchedCapCells p M) ∧ F ⊆ frontier (rootOpen p M)}

theorem notchedBoundaryCells_finite {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) : (notchedBoundaryCells p M).Finite :=
  (finite_polytopalFaceClosure (notchedCapCells_finite p M)
    (fun _ hF => notchedCapCells_finite_vertex_hull hp hlarge hF)).subset
      (fun _ hF => hF.1)

private theorem boundary_face_from_support {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M)
    {P : Set (Ambient p)} (hP : P ∈ notchedCapCells p M)
    (l : Ambient p →L[ℝ] ℝ) (c : ℝ) (hle : ∀ y ∈ P, l y ≤ c)
    (hout : ∀ y ∈ P, l y=c → y ∉ rootOpen p M)
    {x : Ambient p} (hx : x ∈ P) (heq : l x=c) :
    ∃ F ∈ notchedBoundaryCells p M, x ∈ F := by
  let F := {y ∈ P | l y=c}
  have hF : IsExposed ℝ P F := isExposed_level_of_le P l c hle
  refine ⟨F,⟨⟨⟨x,hx,heq⟩,P,hP,hF⟩,?_⟩,hx,heq⟩
  rintro y ⟨hy,he⟩
  rw [(rootOpen_isOpen p M).frontier_eq]
  refine ⟨?_,hout y hy he⟩
  rw [← sUnion_notchedCapCells hp hlarge]
  exact ⟨P,hP,hy⟩

/-- Coverage is constructed from literal supporting faces; it is not a
boundary-fitting hypothesis appended to a mesh record. -/
theorem notched_boundary_point_has_cell {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) {x : Ambient p}
    (hx : x ∈ frontier (rootOpen p M)) :
    ∃ F ∈ notchedBoundaryCells p M, x ∈ F := by
  rw [(rootOpen_isOpen p M).frontier_eq] at hx
  have hclosed := hx.1
  rw [closure_rootOpen_eq hp hlarge] at hclosed
  by_cases houter : x ∈ outerBox p M
  · have hnotch : x.1 ∈ notchFootprint p ∧ x.2 ∈ Icc (0 : ℝ) 1 := by
      by_contra h
      exact hx.2 ⟨houter.1,abs_lt.mp houter.2,h⟩
    have hweak := (mouth_weak_iff_closed_notch p M hclosed.1).mpr hnotch
    have hnstrict : ¬ ∀ i, mouthPlane p i x < mouthLevel p i := by
      intro h
      apply hclosed.2
      rw [openMouth_eq_strict_planes]
      exact h
    obtain ⟨i,hi⟩ := not_forall.mp hnstrict
    have hei : mouthPlane p i x=mouthLevel p i :=
      le_antisymm (hweak i) (le_of_not_gt hi)
    let σ : MouthPlaneIndex p → Bool := fun j => if j=i then false else true
    let P := hyperplaneSignCell (outerClosedBox p M) (mouthPlane p) (mouthLevel p) σ
    have hxP : x ∈ P := by
      apply (mem_hyperplaneSignCell _ _ _ _ x).mpr
      refine ⟨hclosed.1,?_⟩
      intro j
      by_cases hj : j=i
      · subst j
        simp [σ,hei]
      · simpa only [σ,if_neg hj,ite_true] using hweak j
    have hP : P ∈ notchedCapCells p M :=
      ⟨⟨x,hxP⟩,σ,⟨i,by simp [σ]⟩,rfl⟩
    have hle : ∀ y ∈ P, (-(mouthPlane p i)) y ≤ -(mouthLevel p i) := by
      intro y hy
      have hyi := ((mem_hyperplaneSignCell _ _ _ σ y).mp hy).2 i
      have hge : mouthLevel p i ≤ mouthPlane p i y := by simpa [σ] using hyi
      change -mouthPlane p i y ≤ -mouthLevel p i
      exact neg_le_neg hge
    have hout : ∀ y ∈ P, (-(mouthPlane p i)) y= -(mouthLevel p i) →
        y ∉ rootOpen p M := by
      intro y hy he
      have he' : mouthPlane p i y=mouthLevel p i := neg_injective he
      have hyweak : ∀ j, mouthPlane p j y ≤ mouthLevel p j := by
        intro j
        by_cases hj : j=i
        · subst j
          exact he'.le
        · have hyj := ((mem_hyperplaneSignCell _ _ _ σ y).mp hy).2 j
          simpa only [σ,if_neg hj,ite_true] using hyj
      have hynotch := (mouth_weak_iff_closed_notch p M hy.1).mp hyweak
      exact fun hyroot => hyroot.2.2 hynotch
    exact boundary_face_from_support hp hlarge hP (-(mouthPlane p i)) (-(mouthLevel p i))
      hle hout hxP (by change -mouthPlane p i x= -mouthLevel p i; rw [hei])
  · have hnstrict : ¬ ∀ i, outerPlane p i x < outerLevel p M i :=
      fun h => houter ((outerBox_iff_strict_planes p M x).mpr h)
    obtain ⟨i,hi⟩ := not_forall.mp hnstrict
    have hei : outerPlane p i x=outerLevel p M i :=
      le_antisymm (outerClosedBox_planes p M hclosed.1 i) (le_of_not_gt hi)
    have hxcover : x ∈ ⋃₀ notchedCapCells p M := by
      rw [sUnion_notchedCapCells hp hlarge]
      exact hx.1
    obtain ⟨P,hP,hxP⟩ := hxcover
    have hPbox : P ⊆ outerClosedBox p M := by
      obtain ⟨_,σ,_,rfl⟩ := hP
      exact hyperplaneSignCell_subset _ _ _ _
    exact boundary_face_from_support hp hlarge hP (outerPlane p i) (outerLevel p M i)
      (fun y hy => outerClosedBox_planes p M (hPbox hy) i)
      (fun y _ he hyroot => by
        have hyo : y ∈ outerBox p M := ⟨hyroot.1,abs_lt.mpr hyroot.2.1⟩
        exact (ne_of_lt ((outerBox_iff_strict_planes p M y).mp hyo i)) he)
      hxP hei

theorem sUnion_notchedBoundaryCells {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M) :
    ⋃₀ notchedBoundaryCells p M=frontier (rootOpen p M) := by
  apply Subset.antisymm
  · rintro x ⟨F,hF,hx⟩
    exact hF.2 hx
  · intro x hx
    obtain ⟨F,hF,hxF⟩ := notched_boundary_point_has_cell hp hlarge hx
    exact ⟨F,hF,hxF⟩

theorem notchedBoundaryCells_closed_under_subfaces {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M)
    {P F : Set (Ambient p)} (hP : P ∈ notchedBoundaryCells p M)
    (hPF : IsExposed ℝ P F) (hne : F.Nonempty) :
    F ∈ notchedBoundaryCells p M :=
  ⟨polytopalFaceClosure_closed_under_subfaces
      (fun _ hQ => notchedCapCells_finite_vertex_hull hp hlarge hQ) hP.1 hPF hne,
    hPF.subset.trans hP.2⟩

/-- The whole genuine root boundary has one actual common source mesh.
Every requested affine copy is its literal image, and its complete faces
resolve the tests supplied for that copy.  The root copy may be included
by choosing the identity affine map as one index. -/
theorem notched_boundary_source_mesh_and_copies {p M : ℕ}
    (hp : 0 < p) (hlarge : 100*100^p < M)
    {β : Type*} [Fintype β] (F : β → Ambient p →ᵃ[ℝ] Ambient p)
    (hF : ∀ i, Function.Injective (F i))
    (tests : β → Finset (Form (Ambient p) × Form (Ambient p))) :
    ∃ B : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
      B.space=frontier (rootOpen p M) ∧ B.faces.Finite ∧
      (∀ s ∈ B.faces, ∃ P ∈ notchedBoundaryCells p M,
        convexHull ℝ (s : Set (Ambient p)) ⊆ P) ∧
      ∀ i, let Bi := RitzMain.Geometry.simplicialComplexAffineImage B (F i) (hF i)
        Bi.space=F i '' frontier (rootOpen p M) ∧ Bi.faces.Finite ∧
        ∀ s ∈ Bi.faces, ∀ q ∈ tests i,
          UniformComparison (convexHull ℝ (s : Set (Ambient p))) q := by
  have hpoly : ∀ P ∈ polytopalFaceClosure (notchedCapCells p M),
      ∃ W : Finset (Ambient p), convexHull ℝ (W : Set (Ambient p))=P :=
    fun _ hP => polytopalFaceClosure_finite_vertex_hull
      (fun _ hQ => notchedCapCells_finite_vertex_hull hp hlarge hQ) hP
  have hinter : ∀ P ∈ polytopalFaceClosure (notchedCapCells p M),
      ∀ Q ∈ polytopalFaceClosure (notchedCapCells p M),
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q) :=
    fun _ hP _ hQ => polytopalFaceClosure_inter_isExposed
      (fun _ hS => notchedCapCells_finite_vertex_hull hp hlarge hS)
      (fun _ hS _ hT => notchedCapCells_inter_isExposed p M hS hT) hP hQ
  obtain ⟨B,hspace,hfinite,hsub,_hcell,hcopies⟩ := source_mesh_and_copies
    (notchedBoundaryCells p M) (notchedBoundaryCells_finite hp hlarge)
    (fun _ hP => hP.1.1) (fun _ hP => hpoly _ hP.1)
    (fun P hP Q hQ => hinter P hP.1 Q hQ.1) F hF tests
  refine ⟨B,hspace.trans (sUnion_notchedBoundaryCells hp hlarge),hfinite,hsub,?_⟩
  intro i
  simpa only [sUnion_notchedBoundaryCells hp hlarge] using hcopies i

end RitzPk.PacketPacking
