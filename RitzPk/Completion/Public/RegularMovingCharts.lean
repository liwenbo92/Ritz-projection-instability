import RitzPk.Completion.Public.RegularMovingGrid

/-! Two copies of one reference filling. One copy carries the unchanged
original charts and feeds the next grid. The other carries the projected
forward maps and genuine local inverse extensions. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical.Moving
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric Filter MeasureTheory
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open PolynomialHistory PolynomialHistory.ClosedFaces
open scoped Classical NNReal Topology ENNReal Distributions

variable {d k m j p : ℕ} {Ω : TopologicalSpace.Opens (E d)} {R : FixedRealization Ω}
  {I : Grid.InitialReservoir R} {B : SiblingBank I k} {A : BirthBudget I B}

def bound (R : FixedRealization Ω) := 2*FixedChart.commonChartBound R

theorem bound_pos (R : FixedRealization Ω) : 0 < bound R :=
  mul_pos (by norm_num) (FixedChart.commonChartBound_pos R)

structure Pair (hd : 2 ≤ d) (S : RawSubdivision R) (m : ℕ) where
  V : FixedRealization Ω
  move : RegularChange Ω
  index : Fin V.mesh.n ≃ Fin S.mesh.n
  ref : ∀ i, (V.mesh.T i).refCell = (S.mesh.T (index i)).refCell
  forward : ∀ i, EqOn (V.mesh.T i).forward
    (move.home hd ∘ (S.mesh.T (index i)).forward) (V.mesh.T i).refCell
  regular : ∀ i, RegularCellExtension (V.mesh.T i) m
  inverse : ∀ i, InverseRegularCellExtension (V.mesh.T i) m
  metric : ∀ i, ClosedCellBiLipschitz (V.mesh.T i) (bound R)
  incidence : ∀ i, ¬ V.mesh.WholeMapAffine i →
    (∃ a, (V.mesh.T i).forward (V.mesh.vertices i a) ∈ frontier (Ω : Set (E d))) ∧
    ((S.mesh.T (index i)).cell ∩ frontier (Ω : Set (E d))).Nonempty

namespace Pair
variable {hd : 2 ≤ d} {S T : RawSubdivision R} (X : Pair hd S m)

def initial : ChartRestrictions R.mesh X.V.mesh (X.move.home hd) where
  parent i := S.parent (X.index i)
  reference _ := AffineMap.id ℝ (E d)
  referenceInto i _ hx := S.referenceInto _ ((X.ref i) ▸ hx)
  forwardIdentity := by
    intro i x hx
    change _ = X.move.home hd ((R.mesh.T (S.parent (X.index i))).forward x)
    rw [← S.forward_eq]
    exact X.forward i hx

def next (Y : Pair hd T m) (D : ChartRestrictions S.mesh T.mesh id) :
    ChartRestrictions X.V.mesh Y.V.mesh (X.move.between Y.move hd) where
  parent i := X.index.symm (D.parent (Y.index i))
  reference i := D.reference (Y.index i)
  referenceInto := by
    intro i x hx
    rw [X.ref,Equiv.apply_symm_apply]
    exact D.referenceInto _ (show x ∈ (T.mesh.T (Y.index i)).refCell by rwa [← Y.ref])
  forwardIdentity := by
    intro i x hx
    let a := Y.index i
    let b := X.index.symm (D.parent a)
    have he : X.index b = D.parent a := X.index.apply_symm_apply _
    have ha : x ∈ (T.mesh.T a).refCell := by rw [← Y.ref]; exact hx
    have hb : D.reference a x ∈ (X.V.mesh.T b).refCell := by
      rw [X.ref,he]
      exact D.referenceInto _ ha
    have hv : (T.mesh.T a).forward x = (S.mesh.T (D.parent a)).forward (D.reference a x) :=
      D.forwardIdentity a ha
    change (Y.V.mesh.T i).forward x = Y.move.home hd
      ((X.move.home hd).symm ((X.V.mesh.T b).forward (D.reference a x)))
    have hw : (X.V.mesh.T b).forward (D.reference a x) =
        X.move.home hd ((S.mesh.T (X.index b)).forward (D.reference a x)) := X.forward b hb
    rw [hw,he,Homeomorph.symm_apply_apply,← hv]
    exact Y.forward i hx
end Pair

section Restrict
variable {V : FixedRealization Ω} (T : RawSubdivision V) (i : Fin T.mesh.n)

def restrictRegular (h : RegularCellExtension (V.mesh.T (T.parent i)) m) :
    RegularCellExtension (T.mesh.T i) m where
  neighborhood := h.neighborhood
  neighborhood_open := h.neighborhood_open
  contains := (T.referenceInto i).trans h.contains
  regular := by rw [T.forward_eq]; exact h.regular
  nonsingular := by
    intro x hx
    rw [T.forward_eq]
    exact h.nonsingular x (T.referenceInto _ hx)

def restrictInverse (h : InverseRegularCellExtension (V.mesh.T (T.parent i)) m) :
    InverseRegularCellExtension (T.mesh.T i) m where
  neighborhood := h.neighborhood
  neighborhood_open := h.neighborhood_open
  contains := (T.physical_subset i).trans h.contains
  regular := by rw [T.inverse_eq]; exact h.regular

end Restrict

section Place
variable {P : ClosedFaces Ω m} {S : RawSubdivision P.realization} {L : ℝ}
  (Z : ProjectionAt P S L) (hd : 2 ≤ d) (hm : 1 ≤ m)

/-- The inverse representative is installed BEFORE the host is filled. -/
def projected : FixedRealization Ω where
  mesh := Z.output hd hm
  faceToFace := (Z.image hd).rawRealization.faceToFace
  compatible := (Z.image hd).rawRealization.compatible
  boundaryFitted := (Z.image hd).rawRealization.boundaryFitted
  chartBound _ := bound P.realization
  chartBiLipschitz i := (Z.image hd).tile_bound i (S.common_biLipschitz i)

variable (t : Fin S.mesh.n) (N : BoundaryFittedMesh (FixedHost.referenceOpen S.mesh t))
  (hN : simplexBoundaryComplex (FixedChart.referenceBasis S.mesh t) ≤ N.complex)

def left := replacementRawSubdivision S.realization t N hN
def right := replacementRawSubdivision (projected Z hd hm) t N hN

theorem same_ref (i : Fin (right Z hd hm t N hN).mesh.n) :
    ((right Z hd hm t N hN).mesh.T i).refCell =
    ((left t N hN (S := S)).mesh.T i).refCell := by
  change ((FixedHost.mesh (projected Z hd hm) t N).T i).refCell =
    ((FixedHost.mesh S.realization t N).T i).refCell
  rcases FixedHost.index_cases (projected Z hd hm) t N i with
    ⟨a,ha,rfl⟩ | ⟨s,rfl⟩
  · change _ = ((FixedHost.mesh S.realization t N).T
      (FixedHost.exteriorIndex S.realization t N a ha)).refCell
    rw [FixedHost.exterior_cell,FixedHost.exterior_cell]
    rfl
  · change _ = ((FixedHost.mesh S.realization t N).T
      (FixedHost.insertedIndex S.realization t N s)).refCell
    rw [FixedHost.inserted_cell,FixedHost.inserted_cell]
    rfl

set_option maxHeartbeats 2600000 in
def place (inside : (S.mesh.T t).cell ⊆ (Ω : Set (E d))) :
    Pair hd (S.trans (left (S := S) t N hN)) m where
  V := (right Z hd hm t N hN).realization
  move := Z.motion
  index := Equiv.refl _
  ref := same_ref Z hd hm t N hN
  forward := by
    intro i x hx
    let U := left (S := S) t N hN
    let W := right Z hd hm t N hN
    change (W.mesh.T i).forward x = Z.motion.home hd ((U.mesh.T i).forward x)
    rw [W.forward_eq,U.forward_eq]
    have hp : W.parent i = U.parent i := by
      change FixedHost.parent (projected Z hd hm) t N i = FixedHost.parent S.realization t N i
      rcases FixedHost.index_cases (projected Z hd hm) t N i with ⟨a,ha,rfl⟩ | ⟨s,rfl⟩
      · exact (FixedHost.parent_exterior (projected Z hd hm) t N a ha).trans
          (FixedHost.parent_exterior S.realization t N a ha).symm
      · exact (FixedHost.parent_inserted (projected Z hd hm) t N s).trans
          (FixedHost.parent_inserted S.realization t N s).symm
    rw [← hp]
    exact (Z.image hd).chart (W.parent i) (W.referenceInto i hx)
  regular i := restrictRegular (right Z hd hm t N hN) i (Z.forward hd hm _)
  inverse i := restrictInverse (right Z hd hm t N hN) i (Z.backward hd hm _)
  metric i := (right Z hd hm t N hN).realization.chartBiLipschitz i
  incidence := by
    intro i hi
    let V := projected Z hd hm
    change ¬ (FixedHost.mesh V t N).WholeMapAffine i at hi
    change (∃ a, ((FixedHost.mesh V t N).T i).forward
      ((FixedHost.mesh V t N).vertices i a) ∈ frontier (Ω : Set (E d))) ∧
      (((FixedHost.mesh S.realization t N).T i).cell ∩ frontier (Ω : Set (E d))).Nonempty
    rcases FixedHost.index_cases V t N i with ⟨u,hu,rfl⟩ | ⟨s,rfl⟩
    · have hn : ¬ (Z.image hd).raw.WholeMapAffine u := by
        intro hf
        apply hi
        unfold MappedMesh.WholeMapAffine
        rw [FixedHost.exterior_cell]
        exact hf
      obtain ⟨a,h1,h2⟩ := Z.incidence hd u hn
      constructor
      · refine ⟨a,?_⟩
        rw [FixedHost.exterior_cell,replacement_exterior_vertices]
        exact h1
      · change (((FixedHost.mesh S.realization t N).T
          (FixedHost.exteriorIndex S.realization t N u hu)).cell ∩ _).Nonempty
        rw [FixedHost.exterior_cell]
        exact ⟨_,CompatibleNodal.physicalVertex_mem S.mesh u a,h2⟩
    · exfalso
      apply hi
      have hdis : Disjoint (S.mesh.T t).cell (frontier (Ω : Set (E d))) := by
        apply Set.disjoint_left.mpr
        intro x hx hf
        exact hf.2 (by simpa only [Ω.isOpen.interior_eq] using inside hx)
      unfold MappedMesh.WholeMapAffine
      rw [FixedHost.inserted_cell]
      exact ⟨_,(Z.interior t hdis).mono (FixedHost.referenceCarrier_subset V t N s)⟩
end Place

end RitzPk.Completion.Public.RegularPhysical.Moving
