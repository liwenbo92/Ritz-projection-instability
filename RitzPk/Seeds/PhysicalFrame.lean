import RitzPk.Interface.TraceGauge
import RitzPk.Response.RealEigenpair
import RitzPk.Theorems.AffineEndpoints

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators
variable {d : ℕ}

structure ChildSimilarity (d : ℕ) where
  ratio : ℝ
  ratioPos : 0 < ratio
  ratioLtOne : ratio < 1
  rotation : E d ≃ₗᵢ[ℝ] E d
  translation : E d

def ChildSimilarity.apply (F : ChildSimilarity d) (x : E d) : E d := F.translation+F.ratio • F.rotation x

def ChildSimilarity.inv (F : ChildSimilarity d) (x : E d) : E d := F.rotation.symm (F.ratio⁻¹ • (x-F.translation))

theorem ChildSimilarity.inv_apply (F : ChildSimilarity d) (x : E d) : F.inv (F.apply x) = x := by
  simp [ChildSimilarity.inv,ChildSimilarity.apply,smul_smul,F.ratioPos.ne']

theorem ChildSimilarity.apply_inv (F : ChildSimilarity d) (x : E d) : F.apply (F.inv x) = x := by
  simp [ChildSimilarity.inv,ChildSimilarity.apply,smul_smul,F.ratioPos.ne']

/-- Whole physical faces on a specified boundary subset. The actual
BoundaryFittedMesh already preserves lower-dimensional contacts. -/
def traceFaceSets {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D) (B : Set (E d)) : Set (Set (E d)) :=
  {S | ∃ s ∈ M.complex.faces, S = convexHull ℝ (s : Set (E d)) ∧ S ⊆ B}

structure PhysicalFrameGeometry (d : ℕ) where
  parent : TopologicalSpace.Opens (E d)
  frame : TopologicalSpace.Opens (E d)
  outer : TopologicalSpace.Opens (E d)
  collar : TopologicalSpace.Opens (E d)
  parentCompactInOuter : closure (parent : Set (E d)) ⊆ (outer : Set (E d))
  parentNonempty : (parent : Set (E d)).Nonempty
  outerBounded : Bornology.IsBounded (outer : Set (E d))
  count : ℕ
  countPos : 0 < count
  child : Fin count → ChildSimilarity d
  childInterior : ∀ i, (child i).apply '' closure (parent : Set (E d)) ⊆ (parent : Set (E d))
  childDisjoint : Pairwise (fun i j => Disjoint ((child i).apply '' closure (parent : Set (E d)))
    ((child j).apply '' closure (parent : Set (E d))))
  frameEq : (frame : Set (E d)) = (parent : Set (E d)) \ ⋃ i, (child i).apply '' closure (parent : Set (E d))
  frameConnected : IsConnected (frame : Set (E d))
  collarEq : (collar : Set (E d)) = (outer : Set (E d)) \ closure (parent : Set (E d))
  frameMesh : BoundaryFittedMesh frame
  capMesh : BoundaryFittedMesh parent
  collarMesh : BoundaryFittedMesh collar
  rootMatch : traceFaceSets frameMesh (frontier (parent : Set (E d))) = traceFaceSets capMesh (frontier (parent : Set (E d)))
  collarMatch : traceFaceSets collarMesh (frontier (parent : Set (E d))) = traceFaceSets capMesh (frontier (parent : Set (E d)))
  childMatch : ∀ i, traceFaceSets frameMesh ((child i).apply '' frontier (parent : Set (E d))) =
    (fun S => (child i).apply '' S) '' traceFaceSets capMesh (frontier (parent : Set (E d)))

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)
abbrev Cell := simplicialTopCells G.frameMesh.complex
noncomputable instance : Fintype G.Cell := (simplicialTopCells_finite _ G.frameMesh.finite_faces).fintype
abbrev cells := simplicialTopCellHull G.frameMesh.complex
abbrev Fields (k : ℕ) := matchedLocalPk (fun _ : G.Cell => k) G.cells
abbrev Boundary := frontier (G.parent : Set (E d))

/-- All selected evaluation cells are actual incident frame cells.
The common anchor is on the complete root; child constants are not set
to zero when assembling a recursive physical field. -/
structure TraceGeometry where
  anchor : G.Boundary
  rootCell : G.Boundary → G.Cell
  rootIncident : ∀ x, x.val ∈ G.cells (rootCell x)
  childCell : Fin G.count → G.Boundary → G.Cell
  childIncident : ∀ i x, (G.child i).apply x.val ∈ G.cells (childCell i x)
  cellNonempty : ∀ i : G.Cell, (interior (G.cells i)).Nonempty
  incidenceConnected : ∀ i j : G.Cell, Relation.ReflTransGen
    (fun i j => ∃ x, x ∈ G.cells i ∧ x ∈ G.cells j) i j

variable (g : G.TraceGeometry) (k : ℕ)
abbrev Gauge := fieldGauge (fun _ : G.Cell => k) G.cells (g.rootCell g.anchor) g.anchor.val

def rawRoot : G.Gauge g k →ₗ[ℝ] (G.Boundary → ℝ) :=
  (fullTrace (fun _ : G.Cell => k) G.cells G.Boundary g.rootCell).comp (G.Gauge g k).subtype

def Trace := (G.rawRoot g k).range

def root : G.Gauge g k →ₗ[ℝ] G.Trace g k := (G.rawRoot g k).codRestrict _ (fun u => ⟨u,rfl⟩)

def rawChild (i : Fin G.count) : G.Gauge g k →ₗ[ℝ] (G.Boundary → ℝ) where
  toFun u x := (u.val.val (g.childCell i x)).val ((G.child i).apply x.val)
  map_add' u v := rfl
  map_smul' r u := rfl

def quotientChild (i : Fin G.count) : G.Gauge g k →ₗ[ℝ] (G.Boundary → ℝ) where
  toFun u x := G.rawChild g k i u x-G.rawChild g k i u g.anchor
  map_add' u v := by funext x; simp [map_add]; ring
  map_smul' r u := by funext x; simp [map_smul,smul_eq_mul]; ring

/-- This is the missing full trace-section producer: compatible boundary
polynomials on the root/children, all complete raw child traces zero on
the chosen section. A root quotient alone does not imply this geometry. -/
structure FullTraceGate where
  childRange : ∀ i u, G.quotientChild g k i u ∈ G.Trace g k
  «section» : G.Trace g k →ₗ[ℝ] G.Gauge g k
  rootSection : ∀ x, G.root g k («section» x) = x
  rawChildZero : ∀ i x, G.rawChild g k i («section» x) = 0

-- Keep compactness as an explicit geometric input to the candidate
-- adapter rather than relying on a fragile inferred compactness rewrite.
def responseFrame (hc : ∀ i : G.Cell, IsCompact (G.cells i)) (gate : G.FullTraceGate g k) :
    ResponseFrame (G.Gauge g k) (G.Trace g k) (Fin G.count) where
  bare := gaugeEnergy (fun _ : G.Cell => k) G.cells hc (g.rootCell g.anchor) g.anchor.val
  bareSymm := pullAction_symm _ (matchedEnergyAction_symm hc) _
  barePos := by
    letI : Nonempty G.Cell := ⟨g.rootCell g.anchor⟩
    exact gaugeEnergy_positive (fun _ : G.Cell => k) G.cells hc g.cellNonempty g.incidenceConnected _ _
  root := G.root g k
  child := fun i => (G.quotientChild g k i).codRestrict _ (gate.childRange i)
  weight := fun i => (G.child i).ratio^(d-2)
  weightNonneg := fun i => pow_nonneg (G.child i).ratioPos.le _
  zeroChild := gate.section
  rootSection := gate.rootSection
  childZero := by
    intro i x
    apply Subtype.ext
    funext y
    change G.rawChild g k i (gate.section x) y-G.rawChild g k i (gate.section x) g.anchor = 0
    rw [gate.rawChildZero]; simp

/-- The frozen physical frame, including an expanding *actual* stationary
transfer. No arbitrary matrix is accepted as a physical seed. The two
physical constructors must prove this existence, not take it as a public
hypothesis. -/
structure FrozenSeed where
  compactCells : ∀ i : G.Cell, IsCompact (G.cells i)
  traceGate : G.FullTraceGate g k
  β : Fin G.count → ℝ
  normalized : ∃ i, |β i| = 1
  bounded : ∀ i, |β i| ≤ 1
  derivativeGate : (∑ i, (G.child i).ratio^(d-2) * |β i| * (G.child i).ratio) ≤ 1
  -- The following instances must be obtained from matchedLocalPk finite
  -- dimension and the range construction in the consumer. The existence
  -- of the expanding pair is the genuinely difficult physical spectral gate.
  finiteGauge : FiniteDimensional ℝ (G.Gauge g k)
  finiteTrace : FiniteDimensional ℝ (G.Trace g k)
  expanding : letI := finiteGauge; letI := finiteTrace
    let F := G.responseFrame g k compactCells traceGate
    Nonempty (ExpandingPair (childSum (F.transfer F.stationaryResponse) (fun i => F.weight i*β i)))
end PhysicalFrameGeometry

/-- A proposition specification, NOT a theorem. The 2D/≥3D constructions
must return coupled physical data and their spectral proof. -/
def PhysicalSeedExists (d k : ℕ) : Prop := ∃ G : PhysicalFrameGeometry d,
  ∃ g : G.TraceGeometry, Nonempty (G.FrozenSeed g k)
end RitzPk
