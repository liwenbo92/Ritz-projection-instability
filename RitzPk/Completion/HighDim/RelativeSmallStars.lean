import RitzPk.Completion.HighDim.SmallCellCuts
import RitzPk.Completion.HighDim.NodalShear

/-!
# Relative small stars without a false clearance from the true boundary

Thin closed carriers can touch root and child boundaries.  The usable
clearance is inside an open neighborhood in the closed frame, represented
as the frame intersected with an ambient open set.  The compact carrier
need not be contained in the open frame.  A positive radius for all these
relative neighborhoods is proved here; sufficiently small whole cells
then give the required closed-star containment, including contact vertices.

The source triangulation corollary constructs such a mesh from actual
finite polytopal cells and comparison cuts.  The relative-extension
corollary retains every already prescribed boundary simplex while keeping
the size bound supplied by the cut cells.  It is intended to be used after
all child cuts are pulled back and the one common root mesh is selected.
The actual packet trial/width partition remains a separate construction.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim.SourceRelative
open Set Metric RitzPk.AffineExpressions RitzMain.Geometry.Collar
open RitzPk.Completion.PolyhedralNeighborhoods RitzMain.Analysis.Sobolev
open scoped Classical

section Clearance
variable {X : Type*} [MetricSpace X] {β : Type*} [Fintype β]

/-- One radius is chosen for the finite collection before the mesh.
Relative neighborhood sets may contain genuine boundary contacts. -/
theorem exists_relative_star_radius (A : Set X) (K U : β → Set X)
    (hK : ∀ i, IsCompact (K i)) (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, K i ⊆ A ∩ U i) :
    ∃ ε > 0, ∀ i, ∀ S : Set X, S ⊆ A →
      (S ∩ K i).Nonempty →
      (∀ x ∈ S, ∀ y ∈ S, dist x y < ε) → S ⊆ A ∩ U i := by
  have hclear : ∀ i, ∃ δ > 0, cthickening δ (K i) ⊆ U i := by
    intro i
    exact (hK i).exists_cthickening_subset_open (hU i)
      (fun _ hx => (hKU i hx).2)
  choose δ hδ hδU using hclear
  have hfinite : ∀ s : Finset β, ∃ ε > 0, ∀ i ∈ s, ε ≤ δ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i s hi ih =>
        obtain ⟨ε,hε,hεs⟩ := ih
        refine ⟨min ε (δ i),lt_min hε (hδ i),?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hεs j hj)
  obtain ⟨ε,hε,hεδ⟩ := hfinite Finset.univ
  refine ⟨ε,hε,?_⟩
  intro i S hSA hmeet hsmall x hx
  obtain ⟨z,hzS,hzK⟩ := hmeet
  refine ⟨hSA hx,hδU i ?_⟩
  exact mem_cthickening_of_dist_le x z (δ i) (K i) hzK
    ((hsmall x hx z hzS).le.trans (hεδ i (Finset.mem_univ i)))

end Clearance

variable {ι : Type*} [Fintype ι] {β : Type*} [Fintype β]

/-- The actual finite source mesh is constructed *after* the common
relative-star radius.  Every simplex incident to any carrier point lies
inside its relative constant neighborhood; this includes every vertex
star needed by the later nodal shear. -/
theorem source_triangulation_with_small_stars
    (C : Set (Set ((ι → ℝ) × ℝ))) (hC : C.Finite)
    (hne : ∀ P ∈ C, P.Nonempty)
    (hpoly : ∀ P ∈ C,
      ∃ W : Finset ((ι → ℝ) × ℝ), convexHull ℝ (W : Set ((ι → ℝ) × ℝ))=P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (extra : Finset (Form ((ι → ℝ) × ℝ) × Form ((ι → ℝ) × ℝ)))
    (K U : β → Set ((ι → ℝ) × ℝ))
    (hK : ∀ i, IsCompact (K i)) (hU : ∀ i, IsOpen (U i))
    (hKU : ∀ i, K i ⊆ (⋃₀ C) ∩ U i) :
    ∃ B : _root_.Geometry.SimplicialComplex ℝ ((ι → ℝ) × ℝ),
      B.space=⋃₀ C ∧ B.faces.Finite ∧
      (∀ s ∈ B.faces, ∃ P ∈ C, convexHull ℝ (s : Set ((ι → ℝ) × ℝ)) ⊆ P) ∧
      (∀ P ∈ C, (restrictComplex B P).space=P) ∧
      (∀ s ∈ B.faces, ∀ q ∈ extra,
        UniformComparison (convexHull ℝ (s : Set ((ι → ℝ) × ℝ))) q) ∧
      (∀ i, ∀ s ∈ B.faces,
        (convexHull ℝ (s : Set ((ι → ℝ) × ℝ)) ∩ K i).Nonempty →
        convexHull ℝ (s : Set ((ι → ℝ) × ℝ)) ⊆ (⋃₀ C) ∩ U i) := by
  obtain ⟨ε,hε,hstars⟩ := exists_relative_star_radius (⋃₀ C) K U hK hU hKU
  obtain ⟨B,hspace,hfinite,hsub,hcell,hsign,hsmall⟩ :=
    source_triangulation_arbitrarily_small C hC hne hpoly hinter extra hε
  refine ⟨B,hspace,hfinite,hsub,hcell,hsign,?_⟩
  intro i s hs hmeet
  apply hstars i (convexHull ℝ (s : Set ((ι → ℝ) × ℝ)))
    (by rw [← hspace]; exact B.convexHull_subset_space hs) hmeet
  exact hsmall s hs

section RelativeExtension
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

theorem extend_prescribed_source_small_cells
    (C D : Set (Set V)) (hDC : D ⊆ C) (hC : C.Finite)
    (hne : ∀ P ∈ C, P.Nonempty)
    (hpoly : ∀ P ∈ C, ∃ W : Finset V, convexHull ℝ (W : Set V)=P)
    (hinter : ∀ P ∈ C, ∀ Q ∈ C,
      IsExposed ℝ P (P ∩ Q) ∧ IsExposed ℝ Q (P ∩ Q))
    (hclosed : ∀ P ∈ C, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ C)
    (hDclosed : ∀ P ∈ D, ∀ F, IsExposed ℝ P F → F.Nonempty → F ∈ D)
    (B : _root_.Geometry.SimplicialComplex ℝ V)
    (hBspace : B.space=⋃₀ D) (hBfinite : B.faces.Finite)
    (hBsub : ∀ s ∈ B.faces, ∃ P ∈ D, convexHull ℝ (s : Set V) ⊆ P)
    (ε : ℝ) (hsmall : ∀ P ∈ C, ∀ x ∈ P, ∀ y ∈ P, dist x y < ε) :
    ∃ L : _root_.Geometry.SimplicialComplex ℝ V,
      L.space=⋃₀ C ∧ L.faces.Finite ∧ restrictComplex L (⋃₀ D)=B ∧
      (∀ P ∈ C, (restrictComplex L P).space=P) ∧
      (∀ s ∈ L.faces, ∃ P ∈ C, convexHull ℝ (s : Set V) ⊆ P) ∧
      (∀ s ∈ L.faces, ∀ x ∈ convexHull ℝ (s : Set V),
        ∀ y ∈ convexHull ℝ (s : Set V), dist x y < ε) := by
  obtain ⟨L,hspace,hfinite,hpres,hcell,hsub⟩ :=
    extend_prescribed_source C D hDC hC hne hpoly hinter hclosed hDclosed
      B hBspace hBfinite hBsub
  refine ⟨L,hspace,hfinite,hpres,hcell,hsub,?_⟩
  intro s hs x hx y hy
  obtain ⟨P,hPC,hsP⟩ := hsub s hs
  exact hsmall P hPC x (hsP hx) y (hsP hy)

end RelativeExtension

theorem activeStarsInside_of_small_hulls {d : ℕ}
    (B : _root_.Geometry.SimplicialComplex ℝ (E d))
    (ℓ : E d →ₗ[ℝ] ℝ) (marked : Set (E d)) (A U : Set (E d))
    (hstars : ∀ s ∈ B.faces,
      (convexHull ℝ (s : Set (E d)) ∩ marked).Nonempty →
      convexHull ℝ (s : Set (E d)) ⊆ A ∩ U) :
    NodalShear.ActiveStarsInside B ℓ marked (A ∩ U) := by
  intro s z hzs hzm _hnormal
  exact hstars s.val s.property.1
    ⟨z,subset_convexHull ℝ _ hzs,hzm⟩

end RitzPk.Completion.HighDim.SourceRelative
