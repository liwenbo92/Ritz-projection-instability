import RitzPk.RawSupply
import RitzPk.Polynomial.LineIdentity

/-!
# Choosing polynomial representatives without changing the trial stage

A mapped mesh can store arbitrary values off its closed reference cells.
Changing those values leaves every physical carrier and every inverse
untouched. Higher derivatives of the polynomials can be tested on the
open reference interiors using the supplied maps.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Completion Completion.Geometry Completion.Public Completion.Public.PolynomialHistory.NodalImage
open Set Metric Filter
open scoped Topology Classical

variable {d q : ℕ} {D : TopologicalSpace.Opens (E d)} {M : MappedMesh D}

/-- A simultaneous choice of extensions from the closed reference cells. -/
structure ForwardRep (M : MappedMesh D) where
  map : Fin M.n → E d → E d
  agrees : ∀ i, EqOn (map i) (M.T i).forward (M.T i).refCell

namespace ForwardRep
variable (P : ForwardRep M)

def cell (i : Fin M.n) : MappedCell d where
  cell := (M.T i).cell
  compactCell := (M.T i).compactCell
  refCell := (M.T i).refCell
  boundedRef := (M.T i).boundedRef
  forward := P.map i
  inverse := (M.T i).inverse
  mapsForward := by
    intro x hx
    rw [P.agrees i hx]
    exact (M.T i).mapsForward hx
  mapsInverse := (M.T i).mapsInverse
  leftInverse := by
    intro x hx
    rw [P.agrees i hx]
    exact (M.T i).leftInverse hx
  rightInverse := by
    intro x hx
    exact (P.agrees i ((M.T i).mapsInverse hx)).trans ((M.T i).rightInverse hx)
  forwardCont := (M.T i).forwardCont.congr (P.agrees i)
  inverseCont := (M.T i).inverseCont
  inverseMeasurable := (M.T i).inverseMeasurable

def mesh : MappedMesh D where
  n := M.n
  nPos := M.nPos
  bounded := M.bounded
  T := P.cell
  vertices := M.vertices
  independent := M.independent
  refSimplex := M.refSimplex
  interiorsFit := M.interiorsFit
  interiorsNonempty := M.interiorsNonempty
  cover := M.cover
  aeDisjoint := M.aeDisjoint

theorem stage (k : ℕ) : P.mesh.pkStage k = M.pkStage k := rfl

theorem fullSpace (k : ℕ) : (P.mesh.pkStage k).V = (M.pkStage k).V := rfl

theorem ritz (k : ℕ) (hd : 2 ≤ d) :
    (P.mesh.pkStage k).ritz hd = (M.pkStage k).ritz hd := rfl

theorem ambientRitz (k : ℕ) (hd : 2 ≤ d) (Ω : TopologicalSpace.Opens (E d)) (h : D ≤ Ω) :
    (P.mesh.pkStage k).ambientRitz Ω h hd = (M.pkStage k).ambientRitz Ω h hd := rfl

theorem face (i : Fin M.n) (s : Finset (Fin (d+1))) :
    P.mesh.physicalFace i s = M.physicalFace i s :=
  Set.image_congr fun _ hx => P.agrees i (FixedChart.referenceFace_subset M i s hx)

theorem faceToFace (h : M.FaceToFace) : P.mesh.FaceToFace := by
  intro i j hij
  obtain ⟨s,t,hs,ht⟩ := h i j hij
  exact ⟨s,t,hs.trans (P.face i s).symm,ht.trans (P.face j t).symm⟩

theorem compatible (h : M.CompatibleMaps) : P.mesh.CompatibleMaps := by
  intro i j hij s t hs ht
  obtain ⟨A,hA,he⟩ := h i j hij s t ((P.face i s).symm.trans hs) ((P.face j t).symm.trans ht)
  refine ⟨A,hA,?_⟩
  intro x hx
  exact (P.agrees j (FixedChart.referenceFace_subset M j t (hA.mapsTo hx))).trans
    ((he hx).trans (P.agrees i (FixedChart.referenceFace_subset M i s hx)).symm)

theorem fitted (h : M.BoundaryFitted) : P.mesh.BoundaryFitted := by
  intro x hx
  obtain ⟨i,s,hi,hs⟩ := h x hx
  refine ⟨i,s,?_⟩
  rw [P.face]
  exact ⟨hi,hs⟩

/-- Actual affine reference restrictions are retained even for the
original off-cell extension. -/
theorem unchanged (R : OneHostReplacement P.mesh) (i : Fin R.mesh.n) :
    EqOn (R.mesh.T i).forward ((M.T (R.parent i)).forward ∘ R.reference i)
      (R.mesh.T i).refCell :=
  fun _ hx => (R.unchanged i hx).trans (P.agrees _ (R.referenceInto i hx))

theorem fullSpace_le (R : OneHostReplacement P.mesh) (k : ℕ) :
    (M.pkStage k).V ≤ (R.mesh.pkStage k).V := R.fullSpace_le k

theorem polynomial_exists (h : M.PolynomialGeometryOn q) :
    ∃ Q : ForwardRep M, Q.mesh.PolynomialGeometry q := by
  choose f hf he using h
  let Q : ForwardRep M :=
    { map := fun i x => WithLp.toLp 2 (fun j => f i j x)
      agrees := by
        intro i x hx
        ext j
        exact (he i j hx).symm }
  exact ⟨Q,hf⟩

/-- At levels without supplied polynomial data use the stored maps.
This case can occur on a finite initial segment. -/
def choosePoly (M : MappedMesh D) (q : ℕ) : ForwardRep M :=
  if h : M.PolynomialGeometryOn q then (polynomial_exists h).choose else
    ⟨fun i => (M.T i).forward,fun _ _ _ => rfl⟩

theorem choosePoly_polynomial (h : M.PolynomialGeometryOn q) :
    (choosePoly M q).mesh.PolynomialGeometry q := by
  rw [choosePoly, dif_pos h]
  exact (polynomial_exists h).choose_spec

/-- Global polynomial extensions are unique by their values on the
nonempty reference interior. -/
theorem unique_polynomial (hP : P.mesh.PolynomialGeometry q)
    {q' : ℕ} (Q : ForwardRep M) (hQ : Q.mesh.PolynomialGeometry q') :
    P.map = Q.map := by
  funext i x
  ext j
  have hn : (interior (M.T i).refCell).Nonempty := by
    rw [← FixedChart.referenceBasis_hull]
    exact affineBasisHull_interior_nonempty _
  apply congrFun (totalDegree_eq_of_eqOn_open (hP i j) (hQ i j) isOpen_interior hn _) x
  intro y hy
  exact congrArg (fun v : E d => v j) ((P.agrees i (interior_subset hy)).trans
    (Q.agrees i (interior_subset hy)).symm)

/-- The derivatives on the closed reference cell are those of the
polynomial. Interior bounds already imply the same closed-cell bound. -/
theorem closed_bound (hP : P.mesh.PolynomialGeometry q) (i : Fin M.n) (j : ℕ)
    {B : ℝ} (hB : ∀ x ∈ interior (M.T i).refCell,
      ‖iteratedFDeriv ℝ j (M.T i).forward x‖ ≤ B)
    (x : E d) (hx : x ∈ (M.T i).refCell) :
    ‖iteratedFDeriv ℝ j (P.map i) x‖ ≤ B := by
  have hs : ContDiff ℝ ⊤ (P.map i) := VectorPolynomial.smooth (q := q) (hP i)
  have hc : IsClosed {y | ‖iteratedFDeriv ℝ j (P.map i) y‖ ≤ B} :=
    isClosed_le (hs.continuous_iteratedFDeriv le_top).norm continuous_const
  have hi : interior (M.T i).refCell ⊆ {y | ‖iteratedFDeriv ℝ j (P.map i) y‖ ≤ B} := by
    intro y hy
    have h := (P.agrees i).eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hy)
    change ‖iteratedFDeriv ℝ j (P.map i) y‖ ≤ B
    rw [(h.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hB y hy
  exact closure_minimal hi hc ((FixedHost.referenceOpen_closure M i).symm.subset hx)

end ForwardRep

/-- The on-reference version takes no derivatives of an arbitrary
off-cell extension at the boundary. -/
structure ReferenceLevel (M : MappedMesh D)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (κ : ℝ) (q : ℕ) (C : ℕ → ℝ) : Prop where
  reference : ∀ i, (M.T i).refCell = affineBasisHull b
  shape : M.ShapeBound κ
  faceToFace : M.FaceToFace
  compatible : M.CompatibleMaps
  fitted : M.BoundaryFitted
  polynomial : M.PolynomialGeometryOn q
  higher : ∀ j : ℕ, 2 ≤ j → j ≤ q → ∀ i x, x ∈ interior (M.T i).refCell →
    ‖iteratedFDeriv ℝ j (M.T i).forward x‖ ≤ C j * diam (M.T i).cell ^ j

theorem ReferenceLevel.realize {b : AffineBasis (Fin (d+1)) ℝ (E d)}
    {κ : ℝ} {C : ℕ → ℝ} (h : ReferenceLevel M b κ q C) :
    PolynomialLevel (ForwardRep.choosePoly M q).mesh b κ q C := by
  let P := ForwardRep.choosePoly M q
  have hp := ForwardRep.choosePoly_polynomial h.polynomial
  exact ⟨h.reference,h.shape,P.faceToFace h.faceToFace,P.compatible h.compatible,P.fitted h.fitted,
    hp,fun j hj hjq i => P.closed_bound hp i j (h.higher j hj hjq i)⟩

end RitzPk.RawSupply
