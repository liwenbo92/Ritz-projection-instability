import RitzPk.Completion.HighDim.NormalKernel
import RitzPk.Completion.Core.PhysicalFieldEnergy
import RitzPk.Completion.Core.CoordinateCompressionEnergy
import RitzPk.Completion.Core.PiecewiseAffineFields
import RitzPk.Completion.Core.PhysicalTraceTransport
import RitzPk.Completion.Core.PiecewiseAffineFrame

/-!
# Fixed-material compression and the actual stationary fields

All mesh choices and the final shear precede h. Positive h selects a
physical mesh together with exact field/trace equivalences; the normal
form and the material signal remain fixed.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators

/-- Central slope h, shoulder slopes 2-h, identity beyond the moving slab.
The shoulder offsets are essential for endpoint matching. -/
def squeezeNormal (h a s : ℝ) : ℝ :=
  if s < -2*a then s
  else if s < -a then (2-h)*s+2*(1-h)*a
  else if s ≤ a then h*s
  else if s ≤ 2*a then (2-h)*s-2*(1-h)*a
  else s

theorem squeezeNormal_zero (h a : ℝ) (ha : 0 < a) : squeezeNormal h a 0 = 0 := by
  rw [squeezeNormal, if_neg (show ¬ (0:ℝ) < -2*a by linarith),
    if_neg (show ¬ (0:ℝ) < -a by linarith), if_pos ha.le, mul_zero]

theorem squeezeNormal_central (h a s : ℝ) (ha : 0 < a)
    (hs : -a ≤ s) (hs' : s ≤ a) : squeezeNormal h a s = h*s := by
  rw [squeezeNormal, if_neg (show ¬ s < -2*a by linarith),
    if_neg (not_lt.mpr hs), if_pos hs']

theorem squeezeNormal_endpoints (h a : ℝ) (ha : 0 < a) :
    squeezeNormal h a (-2*a) = -2*a ∧ squeezeNormal h a (2*a) = 2*a := by
  constructor
  · simp only [squeezeNormal, lt_self_iff_false, if_false]
    rw [if_pos (by linarith : -2*a < -a)]
    ring
  · simp only [squeezeNormal]
    rw [if_neg (by linarith : ¬ 2*a < -2*a),
      if_neg (by linarith : ¬ 2*a < -a),
      if_neg (by linarith : ¬ 2*a ≤ a), if_pos le_rfl]
    ring

theorem squeezeNormal_slopes (h : ℝ) (hh : 0 < h) (hh' : h < 1) :
    0 < h ∧ 0 < 2-h ∧ 0 < (1:ℝ) := ⟨hh, by linarith, by norm_num⟩

variable {d k : ℕ} {p : PacketParameters d k}

/-- The material mesh is prepared for compression before h is chosen.
This data is produced by the routing/common-mesh constructor. It is not
asserted to exist for an arbitrary material triangulation: that would
lose the necessary slab and common-refinement hypotheses. -/
structure CompressionBlueprint (Q : MaterialGeometry d k p) where
  delta : ℝ
  delta_pos : 0 < delta
  delta_le_one : delta ≤ 1
  map : ∀ h : ℝ, 0 < h → h < delta → E d ≃ₜ E d
  tangentialFixed : ∀ h hh hs x,
    p.tangentialProjection (map h hh hs x) = p.tangentialProjection x
  outsideSlab : ∀ h hh hs x, 2*Q.slabWidth ≤ |p.normalCoordinate x| → map h hh hs x = x
  slabInvariant : ∀ h hh hs x,
    |p.normalCoordinate (map h hh hs x)| ≤ 2*Q.slabWidth ↔
      |p.normalCoordinate x| ≤ 2*Q.slabWidth
  thinAffine : ∀ h hh hs a, ∀ i ∈ Q.network a, ∀ x ∈ Q.G.cells i,
    map h hh hs x = x+((h-1)*p.normalCoordinate x) • Q.normalAxis
  frameCellAffine : ∀ h hh hs i, ∃ A : E d ≃ᵃ[ℝ] E d,
    EqOn (map h hh hs) A (Q.G.cells i)
  capCellAffine : ∀ h hh hs i, ∃ A : E d ≃ᵃ[ℝ] E d,
    EqOn (map h hh hs) A (Q.G.capCells i)
  collarCellAffine : ∀ h hh hs (i : simplicialTopCells Q.G.collarMesh.complex),
    ∃ A : E d ≃ᵃ[ℝ] E d,
      EqOn (map h hh hs) A (simplicialTopCellHull Q.G.collarMesh.complex i)
  parentImage : ∀ h hh hs,
    map h hh hs '' (Q.G.parent : Set (E d)) = (Q.G.parent : Set (E d))
  outerImage : ∀ h hh hs,
    map h hh hs '' (Q.G.outer : Set (E d)) = (Q.G.outer : Set (E d))
  childImage : ∀ h hh hs i,
    map h hh hs '' ((Q.G.child i).apply '' (Q.G.parent : Set (E d))) =
      (Q.G.child i).apply '' (Q.G.parent : Set (E d))
  childConjugacy : ∀ h hh hs i x,
    x ∈ frontier (Q.G.parent : Set (E d)) →
    map h hh hs ((Q.G.child i).apply x) = (Q.G.child i).apply (map h hh hs x)

namespace CompressionBlueprint
variable {Q : MaterialGeometry d k p} (B : CompressionBlueprint Q)

/-- Complete frame fields on the literal image cell family are already
constructible from the prepared blueprint. Reindexing this family by
the image simplicial complex is a separate geometric construction. -/
def frameFieldsEquiv (h : ℝ) (hh : 0 < h) (hs : h < B.delta) :
    Q.G.Fields k ≃ₗ[ℝ] matchedLocalPk (fun _ : Q.G.Cell => k)
      (fun i => B.map h hh hs '' Q.G.cells i) :=
  piecewiseAffineMatchedEquiv (B.map h hh hs) (B.map h hh hs).injective
    (fun _ : Q.G.Cell => k) Q.G.cells
    (fun i => (B.frameCellAffine h hh hs i).choose)
    (fun i => (B.frameCellAffine h hh hs i).choose_spec)

theorem frameFieldsEquiv_value (h : ℝ) (hh : 0 < h) (hs : h < B.delta)
    (u : Q.G.Fields k) (i : Q.G.Cell) {x : E d} (hx : x ∈ Q.G.cells i) :
    ((B.frameFieldsEquiv h hh hs u).val i).val (B.map h hh hs x) = (u.val i).val x :=
  piecewiseAffineMatchedEquiv_value _ _ _ _ _ _ u i hx

/-- The one common anchor is carried to its physical image. No raw child
constant is discarded or independently normalized. -/
def frameGaugeEquiv (h : ℝ) (hh : 0 < h) (hs : h < B.delta) :
    Q.H ≃ₗ[ℝ] fieldGauge (fun _ : Q.G.Cell => k)
      (fun i => B.map h hh hs '' Q.G.cells i)
      (Q.g.rootCell Q.g.anchor) (B.map h hh hs Q.g.anchor.val) :=
  piecewiseAffineGaugeEquiv (B.map h hh hs) (B.map h hh hs).injective
    (fun _ : Q.G.Cell => k) Q.G.cells
    (fun i => (B.frameCellAffine h hh hs i).choose)
    (fun i => (B.frameCellAffine h hh hs i).choose_spec)
    (Q.g.rootCell Q.g.anchor) Q.g.anchor.val (Q.g.rootIncident Q.g.anchor)

theorem frameGaugeEquiv_value (h : ℝ) (hh : 0 < h) (hs : h < B.delta)
    (u : Q.H) (i : Q.G.Cell) {x : E d} (hx : x ∈ Q.G.cells i) :
    ((B.frameGaugeEquiv h hh hs u).val.val i).val (B.map h hh hs x) =
      (u.val.val i).val x :=
  piecewiseAffineGaugeEquiv_value _ _ _ _ _ _ _ _ _ u i hx

/-- Ordinary cap modes are transported in full, before any stationary
condensation or spectral choice. -/
def capFieldsEquiv (h : ℝ) (hh : 0 < h) (hs : h < B.delta) :
    matchedLocalPk (fun _ : Q.G.CapCell => k) Q.G.capCells ≃ₗ[ℝ]
      matchedLocalPk (fun _ : Q.G.CapCell => k)
        (fun i => B.map h hh hs '' Q.G.capCells i) :=
  piecewiseAffineMatchedEquiv (B.map h hh hs) (B.map h hh hs).injective
    (fun _ : Q.G.CapCell => k) Q.G.capCells
    (fun i => (B.capCellAffine h hh hs i).choose)
    (fun i => (B.capCellAffine h hh hs i).choose_spec)

/-- The same physical map transports every collar field, so its matching
data can be assembled with the transported frame and cap later. -/
def collarFieldsEquiv (h : ℝ) (hh : 0 < h) (hs : h < B.delta) :
    matchedLocalPk (fun _ : simplicialTopCells Q.G.collarMesh.complex => k)
      (simplicialTopCellHull Q.G.collarMesh.complex) ≃ₗ[ℝ]
      matchedLocalPk (fun _ : simplicialTopCells Q.G.collarMesh.complex => k)
        (fun i => B.map h hh hs '' simplicialTopCellHull Q.G.collarMesh.complex i) :=
  piecewiseAffineMatchedEquiv (B.map h hh hs) (B.map h hh hs).injective
    (fun _ : simplicialTopCells Q.G.collarMesh.complex => k)
    (simplicialTopCellHull Q.G.collarMesh.complex)
    (fun i => (B.collarCellAffine h hh hs i).choose)
    (fun i => (B.collarCellAffine h hh hs i).choose_spec)

end CompressionBlueprint

/-- One actual compressed physical frame; the field and trace transports
are full linear equivalences. Every child index is retained. -/
structure CompressedGeometry (Q : MaterialGeometry d k p) (h : ℝ) where
  G : PhysicalFrameGeometry d
  g : G.TraceGeometry
  compactCells : ∀ i : G.Cell, IsCompact (G.cells i)
  gate : G.FullTraceGate g k
  finiteGauge : FiniteDimensional ℝ (G.Gauge g k)
  finiteTrace : FiniteDimensional ℝ (G.Trace g k)
  transform : E d ≃ₜ E d
  thinAffine : ∀ a, ∀ i ∈ Q.network a, ∀ x ∈ Q.G.cells i,
    transform x = x + ((h-1)*p.normalCoordinate x) • Q.normalAxis
  tangentialFixed : ∀ x, p.tangentialProjection (transform x) = p.tangentialProjection x
  outsideSlab : ∀ x, 2*Q.slabWidth ≤ |p.normalCoordinate x| → transform x = x
  slabInvariant : ∀ x, |p.normalCoordinate (transform x)| ≤ 2*Q.slabWidth ↔
    |p.normalCoordinate x| ≤ 2*Q.slabWidth
  frame_eq : G.frame = Q.G.frame
  frameImage : transform '' (Q.G.frame : Set (E d)) = (G.frame : Set (E d))
  outer_eq : G.outer = Q.G.outer
  cellIndex : Q.G.Cell ≃ G.Cell
  cellImage : ∀ i, transform '' Q.G.cells i = G.cells (cellIndex i)
  childIndex : Fin Q.G.count ≃ Fin G.count
  childRatio : ∀ i, (G.child (childIndex i)).ratio = (Q.G.child i).ratio
  childConjugacy : ∀ i x, x ∈ frontier (Q.G.parent : Set (E d)) →
    transform ((Q.G.child i).apply x) = (G.child (childIndex i)).apply (transform x)
  field : Q.H ≃ₗ[ℝ] G.Gauge g k
  trace : Q.X ≃ₗ[ℝ] G.Trace g k
  fieldValue : ∀ u : Q.H, ∀ i x, x ∈ Q.G.cells i →
    ((field u).val.val (cellIndex i)).val (transform x) = (u.val.val i).val x
  rootCommutes : ∀ u, G.root g k (field u) = trace (Q.frame.root u)
  childCommutes : ∀ i u,
    (G.responseFrame g k compactCells gate).child (childIndex i) (field u) =
      trace (Q.frame.child i u)
  capConnected : ∀ i j : G.CapCell, Relation.ReflTransGen
    (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j

namespace CompressedGeometry
variable {Q : MaterialGeometry d k p} {h : ℝ} (C : CompressedGeometry Q h)

abbrev H := C.G.Gauge C.g k
abbrev X := C.G.Trace C.g k
instance : FiniteDimensional ℝ C.H := C.finiteGauge
instance : FiniteDimensional ℝ C.X := C.finiteTrace

def frame : ResponseFrame C.H C.X (Fin C.G.count) :=
  C.G.responseFrame C.g k C.compactCells C.gate

/-- The actual physical stationary response, in fixed material trace
coordinates. No new matrix is chosen independently of minimization. -/
def S : RealAction Q.X := pullAction C.frame.stationaryResponse.S C.trace.toLinearMap

def U : Q.X →ₗ[ℝ] Q.H :=
  C.field.symm.toLinearMap.comp
    ((C.frame.lift C.frame.stationaryResponse.S C.frame.stationaryResponse.psd).comp
      C.trace.toLinearMap)

def physicalTransfer : Module.End ℝ C.X :=
  childSum (C.frame.transfer C.frame.stationaryResponse) C.frame.weight

def M : Module.End ℝ Q.X :=
  C.trace.symm.toLinearMap.comp (C.physicalTransfer.comp C.trace.toLinearMap)

theorem S_symmetric : actionSymmetric C.S :=
  pullAction_symm _ C.frame.stationaryResponse.symm C.trace.toLinearMap

theorem S_positive : actionPositive C.S := by
  intro x hx
  apply C.frame.fixed_positive C.frame.stationaryResponse
  intro hz
  apply hx
  exact C.trace.injective (by simpa using hz)

theorem physical_weight_sum : ∑ i, C.frame.weight i = 3 := by
  have h := (Equiv.sum_comp C.childIndex (fun i => C.frame.weight i))
  rw [← h]
  change (∑ i, (C.G.child (C.childIndex i)).ratio^(d-2)) = 3
  simp_rw [C.childRatio]
  exact Q.weight_sum

theorem U_root (x : Q.X) : Q.frame.root (C.U x) = x := by
  apply C.trace.injective
  rw [← C.rootCommutes]
  change C.G.root C.g k
    (C.field (C.field.symm (C.frame.lift C.frame.stationaryResponse.S
      C.frame.stationaryResponse.psd (C.trace x)))) = C.trace x
  rw [C.field.apply_symm_apply]
  exact C.frame.lift_trace _ _ _

/-- All child fields and the root are the same physical minimizing field.
This is the precise material residual needed by the normal separator. -/
theorem stationary_residual (x : Q.X) :
    Q.contrast (C.U x) = C.M x-(3/2 : ℝ) • x := by
  apply C.trace.injective
  rw [Q.contrast_apply, map_sub, map_sum, map_smul, C.U_root]
  have hc (i : Fin Q.G.count) :
      C.trace (Q.frame.child i (C.U x)) =
        C.frame.transfer C.frame.stationaryResponse (C.childIndex i) (C.trace x) := by
    rw [← C.childCommutes]
    simp only [U, LinearMap.comp_apply, LinearEquiv.coe_coe,
      C.field.apply_symm_apply, ResponseFrame.transfer] <;> rfl
  simp_rw [map_smul, hc]
  have hsum : (∑ i, Q.weight i •
      C.frame.transfer C.frame.stationaryResponse (C.childIndex i) (C.trace x)) =
      C.physicalTransfer (C.trace x) := by
    have h := Equiv.sum_comp C.childIndex (fun i =>
      C.frame.weight i • C.frame.transfer C.frame.stationaryResponse i (C.trace x))
    simpa only [physicalTransfer, childSum, LinearMap.sum_apply,
      LinearMap.smul_apply, frame, PhysicalFrameGeometry.responseFrame,
      C.childRatio, MaterialGeometry.weight] using h
  rw [hsum]
  simp only [M, LinearMap.comp_apply, LinearEquiv.coe_coe, map_sub, map_smul,
    C.trace.apply_symm_apply]

theorem aggregate_energy (x : Q.X) : C.S (C.M x) (C.M x) ≤ 3*C.S x x := by
  have he := C.frame.aggregate_energy_bound C.frame.stationaryResponse C.physical_weight_sum (C.trace x)
  change C.frame.stationaryResponse.S (C.trace (C.M x)) (C.trace (C.M x)) ≤
    3*C.frame.stationaryResponse.S (C.trace x) (C.trace x)
  simp only [M, LinearMap.comp_apply, LinearEquiv.coe_coe, C.trace.apply_symm_apply]
  exact he

theorem M_conjugacy (x : Q.X) : C.physicalTransfer (C.trace x) = C.trace (C.M x) := by
  simp only [M, LinearMap.comp_apply, LinearEquiv.coe_coe, C.trace.apply_symm_apply]

end CompressedGeometry

namespace CompressionBlueprint
variable {Q : MaterialGeometry d k p} (B : CompressionBlueprint Q)

/-- At a selected positive parameter, use exactly the prepared blueprint
data. No image mesh, trace equivalence or closed-child invariance is
added as an extra input to the original blueprint. -/
def physicalMap (h : ℝ) (hh : 0 < h) (hs : h < B.delta) :
    PiecewiseAffineFrameMap Q.G where
  map := B.map h hh hs
  frameCellAffine := B.frameCellAffine h hh hs
  capCellAffine := B.capCellAffine h hh hs
  collarCellAffine := B.collarCellAffine h hh hs
  parentImage := B.parentImage h hh hs
  outerImage := B.outerImage h hh hs
  childImage := B.childImage h hh hs
  childConjugacy := B.childConjugacy h hh hs

/-- Exact cell and boundary identities supply the generic transport
constructor. Its full field, gauge and trace equivalences are derived
outputs, not premises of this data. -/
def traceTransport (h : ℝ) (hh : 0 < h) (hs : h < B.delta) :
    PhysicalTraceTransportData Q.G (B.physicalMap h hh hs).transportedFrame
      Q.g ((B.physicalMap h hh hs).transportedTraceGeometry Q.g) where
  map := B.map h hh hs
  cellIndex := (B.physicalMap h hh hs).frameTopCellEquiv
  cellImage := (B.physicalMap h hh hs).frame_cellImage
  cellAffine := B.frameCellAffine h hh hs
  boundary := (B.physicalMap h hh hs).boundaryEquiv
  boundaryValue := (B.physicalMap h hh hs).boundaryEquiv_apply_coe
  anchor := (B.physicalMap h hh hs).transportedTraceGeometry_anchor Q.g
  childIndex := Equiv.refl (Fin Q.G.count)
  childConjugacy := by
    intro i x
    exact B.childConjugacy h hh hs i x.val x.property

/-- Construct the entire original compressed record on the actual image
meshes. Parent, frame, collar, outer domain and every child similarity
are retained. Full nodal interpolation supplies the trace gate on the
new mesh, while actual substitution supplies the complete trace-range
equivalence and its root/child commuting identities. -/
def constructedGeometry (h : ℝ) (hh : 0 < h) (hs : h < B.delta) :
    CompressedGeometry Q h := by
  let J := B.physicalMap h hh hs
  let G := J.transportedFrame
  let g := J.transportedTraceGeometry Q.g
  let T := B.traceTransport h hh hs
  let hc : ∀ i : G.Cell, IsCompact (G.cells i) :=
    simplicialTopCellHull_isCompact G.frameMesh.complex
  let gate : G.FullTraceGate g k := G.fullTraceGateFromMesh g k (by have := p.degree; omega)
  letI : FiniteDimensional ℝ Q.H := Q.finiteGauge
  letI : FiniteDimensional ℝ Q.X := Q.finiteTrace
  refine {
    G := G
    g := g
    compactCells := hc
    gate := gate
    finiteGauge := FiniteDimensional.of_injective (T.gauge k).symm.toLinearMap
      (T.gauge k).symm.injective
    finiteTrace := FiniteDimensional.of_injective (T.trace k).symm.toLinearMap
      (T.trace k).symm.injective
    transform := B.map h hh hs
    thinAffine := B.thinAffine h hh hs
    tangentialFixed := B.tangentialFixed h hh hs
    outsideSlab := B.outsideSlab h hh hs
    slabInvariant := B.slabInvariant h hh hs
    frame_eq := rfl
    frameImage := J.frameImage
    outer_eq := rfl
    cellIndex := T.cellIndex
    cellImage := T.cellImage
    childIndex := T.childIndex
    childRatio := fun _ => rfl
    childConjugacy := B.childConjugacy h hh hs
    field := T.gauge k
    trace := T.trace k
    fieldValue := ?_
    rootCommutes := T.root_commutes k
    childCommutes := T.child_commutes k Q.compactCells Q.gate hc gate
    capConnected := J.transportedCapConnected Q.capConnected }
  intro u i x hx
  exact T.gauge_value k u i hx

end CompressionBlueprint

theorem compressedGeometry_interval (Q : MaterialGeometry d k p)
    (B : CompressionBlueprint Q) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ h : ℝ, 0 < h → h < δ → Nonempty (CompressedGeometry Q h) := by

  exact ⟨B.delta, B.delta_pos, B.delta_le_one,
    fun h hh hs => ⟨B.constructedGeometry h hh hs⟩⟩

/-- The stored material normal is exactly a unit Euclidean basis vector. -/
theorem normalAxis_eq_basisFun (Q : MaterialGeometry d k p) :
    Q.normalAxis = EuclideanSpace.basisFun (Fin d) ℝ p.normalIndex := by
  ext i
  simp [MaterialGeometry.normalAxis, EuclideanSpace.basisFun_apply]

/-- The prepared map is the coordinate compression on each selected
thin cell; nothing is asserted about its shoulder-cell derivatives. -/
theorem thinCell_compression_eq (Q : MaterialGeometry d k p) (h : ℝ)
    (C : CompressedGeometry Q h) (a : Fin 3) (i : Q.G.Cell)
    (hi : i ∈ Q.network a) :
    EqOn C.transform (coordinateCompressionLinear p.normalIndex h) (Q.G.cells i) := by
  intro x hx
  rw [C.thinAffine a i hi x hx, coordinateCompressionLinear_apply,
    normalAxis_eq_basisFun] <;> rfl

theorem thinCell_compression_image (Q : MaterialGeometry d k p) (h : ℝ)
    (C : CompressedGeometry Q h) (a : Fin 3) (i : Q.G.Cell)
    (hi : i ∈ Q.network a) :
    coordinateCompressionLinear p.normalIndex h '' Q.G.cells i =
      C.G.cells (C.cellIndex i) := by
  rw [← C.cellImage i]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, thinCell_compression_eq Q h C a i hi hy⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, (thinCell_compression_eq Q h C a i hi hy).symm⟩

/-- Actual polynomial normal energy on one thin cell is bounded by h
times the complete Dirichlet energy on that cell's physical image. -/
theorem thinCell_normal_energy_le (Q : MaterialGeometry d k p)
    (h : ℝ) (hh : 0 < h) (C : CompressedGeometry Q h) (u : Q.H)
    (a : Fin 3) (i : Q.G.Cell) (hi : i ∈ Q.network a) :
    (∫ x in Q.G.cells i,
      inner ℝ (gradient (u.val.val i).val x) Q.normalAxis *
      inner ℝ (gradient (u.val.val i).val x) Q.normalAxis) ≤
      h * ∫ x in C.G.cells (C.cellIndex i),
        inner ℝ (gradient ((C.field u).val.val (C.cellIndex i)).val x)
          (gradient ((C.field u).val.val (C.cellIndex i)).val x) := by
  have heq : EqOn
      (fun x => ((C.field u).val.val (C.cellIndex i)).val
        (coordinateCompressionLinear p.normalIndex h x))
      (u.val.val i).val (Q.G.cells i) := by
    intro x hx
    dsimp only
    rw [← thinCell_compression_eq Q h C a i hi hx]
    exact C.fieldValue u i x hx
  have hn := coordinateCompression_normal_energy_le p.normalIndex hh
    (Q.compactCells i) (convex_convexHull ℝ _)
    ((totalDegree_contDiff (u.val.val i).property).of_le (by simp))
    ((totalDegree_contDiff ((C.field u).val.val (C.cellIndex i)).property).of_le (by simp))
    heq
  simpa only [← normalAxis_eq_basisFun Q, thinCell_compression_image Q h C a i hi] using hn

/-- Disjoint network index sets do not count any physical cell twice.
Nonnegative energy on every remaining cell is retained. -/
theorem network_sum_le_total (Q : MaterialGeometry d k p)
    (f : Q.G.Cell → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ a : Fin 3, ∑ i ∈ Q.network a, f i) ≤ ∑ i : Q.G.Cell, f i := by
  classical
  rw [← Finset.sum_biUnion (fun a _ b _ hab => Q.networkDisjoint hab)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => hf i)

/-- The fixed normal form is controlled by physical Dirichlet energy.
The estimate uses only thin cells, each having exact diag(I,h) Jacobian. -/
theorem compressed_normal_le (Q : MaterialGeometry d k p) (N : NormalMaterial Q)
    (h : ℝ) (hh : 0 < h) (C : CompressedGeometry Q h) (u : Q.H) :
    N.N u u ≤ h*C.frame.bare (C.field u) (C.field u) := by

  let e : C.G.Cell → ℝ := fun j => ∫ x in C.G.cells j,
    inner ℝ (gradient ((C.field u).val.val j).val x)
      (gradient ((C.field u).val.val j).val x)
  have he : ∀ j, 0 ≤ e j := by
    intro j
    apply integral_nonneg
    intro x
    exact real_inner_self_nonneg
  rw [N.formula]
  calc
    Q.normalPair u u ≤ ∑ a : Fin 3, ∑ i ∈ Q.network a, h*e (C.cellIndex i) := by
      unfold MaterialGeometry.normalPair
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro i hi
      exact thinCell_normal_energy_le Q h hh C u a i hi
    _ = h*(∑ a : Fin 3, ∑ i ∈ Q.network a, e (C.cellIndex i)) := by
      simp only [Finset.mul_sum]
    _ ≤ h*(∑ i : Q.G.Cell, e (C.cellIndex i)) :=
      mul_le_mul_of_nonneg_left
        (network_sum_le_total Q (fun i => e (C.cellIndex i)) (fun i => he _)) hh.le
    _ = h*(∑ j : C.G.Cell, e j) := by rw [Equiv.sum_comp C.cellIndex e]
    _ = h*C.frame.bare (C.field u) (C.field u) := rfl

/-- The entire boundary trial, including the stage-two true additive
constant, produces the same pointwise trial after shear and compression.
The bound concerns that trial; it does not prescribe the minimizers. -/
structure FullBoundaryTrial (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (R : FullPortReadout Q) (P : KernelPortIdentity Q N R) where
  field : Q.H
  root : Q.frame.root field = P.signal
  rawChildren : ∀ i x,
    Q.G.rawChild Q.g k i field x =
      (1/2 : ℝ)*P.signal.val x +
        (if p.stage ⟨i.val, by rw [← Q.count_eq]; exact i.isLt⟩ then 1/2 else 0) -
        (1/2 : ℝ)*PacketParameters.ridge
          (Q.g.anchor.val ⟨0, by have := p.dimension; omega⟩)
  children : ∀ i, Q.frame.child i field = (1/2 : ℝ) • P.signal
  C₀ : ℝ
  positive : 0 < C₀
  bound : ∀ h : ℝ, 0 < h → ∀ C : CompressedGeometry Q h,
    C.frame.bare (C.field field) (C.field field) ≤ C₀

/-- The physical trial is unchanged as an assembled function on the
same actual frame. The image-cell identity selects a genuine incident
compressed cell; the uncompressed cell at the image point can differ.
The whole-slab tangential profile handles precisely that distinction. -/
theorem trial_glued_eqOn (Q : MaterialGeometry d k p) (h : ℝ)
    (C : CompressedGeometry Q h) :
    EqOn (gluedPk (C.field Q.trial).val) (gluedPk Q.trial.val)
      (C.G.frame : Set (E d)) := by
  intro x hx
  have hxImage : x ∈ C.transform '' (Q.G.frame : Set (E d)) := by
    rw [C.frameImage]
    exact hx
  obtain ⟨y, hy, rfl⟩ := hxImage
  obtain ⟨i, hi⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover Q.G.frame Q.G.frameMesh.complex
      Q.G.frameMesh.finite_faces Q.G.frameMesh.carrier_eq hy)
  have hImageCell : C.transform y ∈ C.G.cells (C.cellIndex i) := by
    rw [← C.cellImage i]
    exact ⟨y, hi, rfl⟩
  rw [gluedPk_on_cell (C.field Q.trial).val (C.cellIndex i) hImageCell,
    C.fieldValue Q.trial i y hi]
  by_cases hslab : |p.normalCoordinate y| ≤ 2*Q.slabWidth
  · have hyImage : C.transform y ∈ (Q.G.frame : Set (E d)) := by
      rw [← C.frame_eq]
      exact hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp
      (simplicialTopCellHull_cover Q.G.frame Q.G.frameMesh.complex
        Q.G.frameMesh.finite_faces Q.G.frameMesh.carrier_eq hyImage)
    rw [gluedPk_on_cell Q.trial.val j hj,
      Q.trialTangential i y hi hslab,
      Q.trialTangential j (C.transform y) hj ((C.slabInvariant y).2 hslab),
      C.tangentialFixed]
  · have hfixed : C.transform y = y :=
      C.outsideSlab y (lt_of_not_ge hslab).le
    rw [hfixed, gluedPk_on_cell Q.trial.val i hi]

/-- The legal whole-slab trial is the same pointwise function before
and after compression. Exact equality follows on the same actual frame;
its physical energy is not estimated using a deteriorating inverse map. -/
theorem trial_energy_preserved (Q : MaterialGeometry d k p) (h : ℝ)
    (C : CompressedGeometry Q h) :
    C.frame.bare (C.field Q.trial) (C.field Q.trial) =
      Q.frame.bare Q.trial Q.trial := by

  exact physicalFrame_bare_eq_of_glued_eqOn C.G Q.G C.g Q.g k k
    C.compactCells Q.compactCells C.gate Q.gate C.frame_eq
    (C.field Q.trial) (C.field Q.trial) Q.trial Q.trial
    (trial_glued_eqOn Q h C) (trial_glued_eqOn Q h C)

/-- The ordinary trial inequality is now assembled from the actual raw
child traces. The stage-two additive constant cancels only when forming
the child quotient; it is present in the physical field. -/
theorem fullBoundaryTrial_exists (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (R : FullPortReadout Q) (P : KernelPortIdentity Q N R) :
    Nonempty (FullBoundaryTrial Q N R P) := by
  have hbase : 0 ≤ Q.frame.bare Q.trial Q.trial :=
    actionPositive_psd _ Q.frame.barePos _
  refine ⟨{
    field := Q.trial
    root := ?_
    rawChildren := ?_
    children := ?_
    C₀ := Q.frame.bare Q.trial Q.trial+1
    positive := by linarith
    bound := ?_ }⟩
  · apply Subtype.ext
    funext x
    change Q.G.rawRoot Q.g k Q.trial x = P.signal.val x
    rw [Q.trialRoot, P.signalFormula]
  · intro i x
    rw [Q.trialChildren, P.signalFormula]
    ring
  · intro i
    apply Subtype.ext
    funext x
    change Q.G.rawChild Q.g k i Q.trial x-Q.G.rawChild Q.g k i Q.trial Q.g.anchor =
      (1/2 : ℝ)*P.signal.val x
    rw [Q.trialChildren, Q.trialChildren, P.signalFormula]
    ring
  · intro h hh C
    rw [trial_energy_preserved]
    linarith

namespace CompressedGeometry
variable {Q : MaterialGeometry d k p} {N : NormalMaterial Q}
  {R : FullPortReadout Q} {P : KernelPortIdentity Q N R}
  {h : ℝ} (C : CompressedGeometry Q h)

theorem stationary_normal_le (hh : 0 < h) (x : Q.X) :
    N.N (C.U x) (C.U x) ≤ h*C.S x x := by
  have hn := compressed_normal_le Q N h hh C (C.U x)
  have he := C.frame.fixed_energy C.frame.stationaryResponse (C.trace x)
  have hchildren : 0 ≤ ∑ i, C.frame.weight i *
      C.frame.stationaryResponse.S
        (C.frame.transfer C.frame.stationaryResponse i (C.trace x))
        (C.frame.transfer C.frame.stationaryResponse i (C.trace x)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (C.frame.weightNonneg i)
      (C.frame.stationaryResponse.psd _)
  have hbare : C.frame.bare (C.field (C.U x)) (C.field (C.U x)) ≤ C.S x x := by
    change _ ≤ C.frame.stationaryResponse.S (C.trace x) (C.trace x)
    simp only [U, LinearMap.comp_apply, LinearEquiv.coe_coe, C.field.apply_symm_apply]
    rw [he]
    exact le_add_of_nonneg_right hchildren
  exact hn.trans (mul_le_mul_of_nonneg_left hbare hh.le)

theorem cheap_root (T : FullBoundaryTrial Q N R P) (hh : 0 < h) :
    C.S P.signal P.signal ≤ 4*T.C₀ := by
  apply C.frame.cheapRoot_of_trial C.frame.stationaryResponse (C.trace P.signal)
    (C.field T.field) T.C₀
  · exact (C.rootCommutes T.field).trans (congrArg C.trace T.root)
  · exact T.bound h hh C
  · intro j
    obtain ⟨i, rfl⟩ := C.childIndex.surjective j
    refine (C.childCommutes i T.field).trans ?_
    rw [T.children, map_smul]
  · exact C.physical_weight_sum

end CompressedGeometry
end RitzPk.Completion.HighDim
