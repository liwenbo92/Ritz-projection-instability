import RitzPk.Seeds.PlanarCollarDomain
import RitzPk.Seeds.PlanarPhysicalFacets
import RitzPk.Interface.PhysicalCap
import RitzPk.Certificates.ConnectedFrameObservation

/-! Coupled physical geometry for the actual planar seed. The finite
sign, coverage and ratio inputs are the outputs of the existing ordered
parameter selection. The collar is a literal enclosing simplex with
its original four inner edges. No expanding transfer is assumed or
asserted by this geometry constructor. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace RitzPk.PlanarGeometry
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry.OrderedRefinement
open scoped Classical

variable (α u η ζ ε : ℝ) (hu : 0<u) (hu' : u<1/8)
variable (hsg : FullSigns α u η ζ ε)
variable (hr : 0<ratioCentral ε ∧ 0<ratioReceiver α u η ζ ε ∧ ratioCentral ε+ratioReceiver α u η ζ ε<1)
variable (hcov : parentBody u=(⋃ i:Fin 18,frameHull α u η ζ ε i)∪centralCapBody α u η ε∪placedReceiverCapBody α u η ζ ε)

theorem fullLabels_injective : Function.Injective fullLabels := by
  intro i j he
  exact (fullLabels_subset_iff i j).mp (le_of_eq he)

theorem frameRanges_injective : Function.Injective (fun i => range (frameBasis α u η ζ ε hsg i)) := by
  intro i j hij
  change range (fullFilledBasis α u η ζ ε hsg (frameIndex i)) =
    range (fullFilledBasis α u η ζ ε hsg (frameIndex j)) at hij
  rw [fullFilledBasis_range,fullFilledBasis_range] at hij
  have hsub : fullLabels (frameIndex i) ⊆ fullLabels (frameIndex j) := by
    intro a ha
    have hm : euclideanFullVertex α u η ζ ε a ∈
        euclideanFullVertex α u η ζ ε '' (fullLabels (frameIndex j) : Set (Fin 14)) := by
      rw [← hij]; exact ⟨a,ha,rfl⟩
    obtain ⟨b,hb,he⟩:=hm
    exact (euclideanFullVertex_injective α u η ζ ε hsg he) ▸ hb
  have he := (fullLabels_subset_iff _ _).mp hsub
  exact Fin.ext (congrArg (Fin.val : Fin 22 → ℕ) he)

/-- Every actual two-sided analytic link has an actual common point in
the open frame. A connection through just a vertex on a removed cut
would not provide this hypothesis. -/
theorem facetLink_open_point (i j : Fin 18)
    (h : InteriorFacetLink (basisUnionOpen (frameBasis α u η ζ ε hsg))
      (basisHull (frameBasis α u η ζ ε hsg)) i j) :
    ∃ x∈interior (basisUnion (frameBasis α u η ζ ε hsg)),
      x∈basisHull (frameBasis α u η ζ ε hsg) i ∧ x∈basisHull (frameBasis α u η ζ ε hsg) j := by
  obtain ⟨_,C,U,δ,hU,hδ,hm,hp,ho⟩:=h
  obtain ⟨y,hy⟩:=hU
  refine ⟨C.point y 0,ho ?_,hm ?_,hp ?_⟩ <;>
    exact ⟨(y,0),⟨hy,by constructor <;> linarith⟩,rfl⟩

theorem planarFrame_connected : IsConnected (basisUnionOpen (frameBasis α u η ζ ε hsg):Set (E 2)) :=
  basisUnion_connected_of_links (frameBasis α u η ζ ε hsg) _
    (facetLink_open_point α u η ζ ε hsg) (physicalFrame_facet_connected α u η ζ ε hsg)

theorem ordinary_closed_eq : closure (basisUnionOpen (ordinaryBasis u hu (by linarith)):Set (E 2))=pairPlane '' parentBody u :=
  (basisUnion_regular _).trans (ordinaryBasis_cover u hu (by linarith))

theorem ordinaryChild_closed_image (i : Fin 2) :
    (planarChild α u η ζ ε hr i).apply '' closure (basisUnionOpen (ordinaryBasis u hu (by linarith)):Set (E 2))=
      basisUnion (childCapBasis α u η ζ ε hsg i) := by
  rw [ordinary_closed_eq u hu hu']
  exact planarChild_closed_images α u η ζ ε hr hsg i

/-- Actual frame geometry with the two-cell ordinary cap and a separate
seven-cell collar. The cap and collar are not parts of the expanding
frame. The enclosing simplex is constructed, not supplied as a premise. -/
def enclosedPlanarFrame : PhysicalFrameGeometry 2 where
  parent := basisUnionOpen (ordinaryBasis u hu (by linarith))
  frame := basisUnionOpen (frameBasis α u η ζ ε hsg)
  outer := enclosingOpen u hu hu'
  collar := basisUnionOpen (collarBasis u hu hu')
  parentCompactInOuter := ordinary_compact_in_enclosing u hu hu'
  parentNonempty := by
    let b:=ordinaryBasis u hu (by linarith)
    refine ⟨Finset.univ.centroid ℝ (b 0),?_⟩
    exact interior_mono (subset_iUnion (basisHull b) 0) (b 0).centroid_mem_interior_convexHull
  outerBounded := enclosing_bounded u hu hu'
  count := 2
  countPos := by decide
  child := planarChild α u η ζ ε hr
  childInterior := by
    intro i
    rw [ordinaryChild_closed_image α u η ζ ε hu hu' hsg hr i,
      ordinary_open_eq_filled u hu (by linarith) α η ζ ε hsg hcov]
    exact planarCaps_strict_clearance α u η ζ ε hsg hu (by linarith) hcov i
  childDisjoint := by
    intro i j hij
    rw [ordinaryChild_closed_image α u η ζ ε hu hu' hsg hr i,
      ordinaryChild_closed_image α u η ζ ε hu hu' hsg hr j]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact childCaps_disjoint α u η ζ ε hsg
    · exact (childCaps_disjoint α u η ζ ε hsg).symm
    · exact (hij rfl).elim
  frameEq := by
    rw [ordinary_open_eq_filled u hu (by linarith) α η ζ ε hsg hcov]
    exact planarChild_frame_eq α u η ζ ε hr hsg hcov
  frameConnected := planarFrame_connected α u η ζ ε hsg
  collarEq := planarCollar_open_eq u hu hu'
  frameMesh := actualPlanarFrameMesh α u η ζ ε hsg
  capMesh := ordinaryCapMesh u hu (by linarith) α η ζ ε hsg hr
  collarMesh := planarCollarMesh u hu hu'
  rootMatch := planar_root_trace_match u hu (by linarith) α η ζ ε hsg hr
  collarMatch := planar_collar_trace_match u hu hu' α η ζ ε hsg hr
  childMatch := planar_child_trace_contract u hu (by linarith) α η ζ ε hsg hr

local notation "G" => enclosedPlanarFrame α u η ζ ε hu hu' hsg hr hcov

/-- The 18 frame indices are the ACTUAL top cells of this geometry. -/
def enclosedFrameCellEquiv : Fin 18 ≃ (G).Cell :=
  basisTopEquiv (frameBasis α u η ζ ε hsg) (frameBasis_inter α u η ζ ε hsg)
    (frameRanges_injective α u η ζ ε hsg)

theorem enclosedFrameCell_hull (i : Fin 18) :
    (G).cells (enclosedFrameCellEquiv α u η ζ ε hu hu' hsg hr hcov i)=basisHull (frameBasis α u η ζ ε hsg) i :=
  basisTopIndex_hull _ _ i

/-- The full-facet chain now lives on the actual finite-element cell
type, not on an unconnected surrogate copy of its index set. -/
theorem enclosedFrame_facet_connected (i j : (G).Cell) :
    Relation.ReflTransGen (InteriorFacetLink (G).frame (G).cells) i j := by
  let e:=enclosedFrameCellEquiv α u η ζ ε hu hu' hsg hr hcov
  have h:=physicalFrame_facet_connected α u η ζ ε hsg (e.symm i) (e.symm j)
  have hm (a b:Fin 18) (h : InteriorFacetLink (basisUnionOpen (frameBasis α u η ζ ε hsg))
      (basisHull (frameBasis α u η ζ ε hsg)) a b) : InteriorFacetLink (G).frame (G).cells (e a) (e b) := by
    obtain ⟨hne,C,U,δ,hU,hδ,hm,hp,ho⟩:=h
    refine ⟨fun he=>hne (e.injective he),C,U,δ,hU,hδ,?_,?_,ho⟩
    · rw [enclosedFrameCell_hull]; exact hm
    · rw [enclosedFrameCell_hull]; exact hp
  have path (a b:Fin 18) (h:Relation.ReflTransGen (InteriorFacetLink
      (basisUnionOpen (frameBasis α u η ζ ε hsg)) (basisHull (frameBasis α u η ζ ε hsg))) a b) :
      Relation.ReflTransGen (InteriorFacetLink (G).frame (G).cells) (e a) (e b) := by
    induction h with
    | refl=>exact .refl
    | tail _ hstep ih=>exact ih.tail (hm _ _ hstep)
  simpa only [e.apply_symm_apply] using path _ _ h

theorem enclosedFrame_incidence_connected (i j : (G).Cell) :
    Relation.ReflTransGen (fun i j => ∃ x,x∈(G).cells i ∧ x∈(G).cells j) i j := by
  have h:=enclosedFrame_facet_connected α u η ζ ε hu hu' hsg hr hcov i j
  induction h with
  | refl=>exact .refl
  | tail _ hstep ih=>
    obtain ⟨_,C,U,δ,hU,hδ,hm,hp,_⟩:=hstep
    obtain ⟨y,hy⟩:=hU
    refine ih.tail ⟨C.point y 0,hm ?_,hp ?_⟩ <;>
      exact ⟨(y,0),⟨hy,by constructor <;> linarith⟩,rfl⟩

/-- Both ordinary cap cells contain the same original vertex r. No
extra cap modes are dropped to get connectedness. -/
theorem enclosedCap_incidence_connected (i j : (G).CapCell) :
    Relation.ReflTransGen (fun i j=>∃ x,x∈(G).capCells i ∧ x∈(G).capCells j) i j := by
  let b:=ordinaryBasis u hu (by linarith)
  let hc:=ordinaryBasis_inter u hu (by linarith) α η ζ ε hsg hr
  obtain ⟨a,ha⟩:=basisTopIndex_surj b hc i
  obtain ⟨c,hc'⟩:=basisTopIndex_surj b hc j
  have h (q:Fin 2):pairPlane (parent u 1)∈basisHull b q:=by
    apply subset_convexHull ℝ
    fin_cases q
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩
  apply Relation.ReflTransGen.single
  refine ⟨pairPlane (parent u 1),?_,?_⟩
  · rw [← ha]
    change pairPlane (parent u 1) ∈ simplicialTopCellHull (basisUnionMesh b hc).complex (basisTopIndex b hc a)
    rw [basisTopIndex_hull]
    exact h a
  · rw [← hc']
    change pairPlane (parent u 1) ∈ simplicialTopCellHull (basisUnionMesh b hc).complex (basisTopIndex b hc c)
    rw [basisTopIndex_hull]
    exact h c

/-- The source gauge is F(α)=0, with F oriented r to v. This actual
point is in the root frontier, not at a cell centroid. -/
def planarAnchor (hα : α∈Icc (0:ℝ) 1) : (G).Boundary := by
  let x:=AffineMap.lineMap (pairPlane (parent u 1)) (pairPlane (parent u 2)) α
  refine ⟨x,?_⟩
  change x∈frontier (basisUnionOpen (ordinaryBasis u hu (by linarith)):Set (E 2))
  rw [ordinary_frontier_eq_edges u hu hu' α η ζ ε hsg hr]
  refine mem_iUnion.mpr ⟨1,?_⟩
  have hconv:Convex ℝ (convexHull ℝ (actualRootEdges u 1:Set (E 2))):=convex_convexHull ℝ _
  have h1:pairPlane (parent u 1)∈convexHull ℝ (actualRootEdges u 1:Set (E 2)):=subset_convexHull ℝ _ (by simp [actualRootEdges])
  have h2:pairPlane (parent u 2)∈convexHull ℝ (actualRootEdges u 1:Set (E 2)):=subset_convexHull ℝ _ (by simp [actualRootEdges])
  simpa only [x,AffineMap.lineMap_apply_module] using hconv h1 h2 (sub_nonneg.mpr hα.2) hα.1 (by ring : 1-α+α=1)

theorem enclosedRootIncident (x:(G).Boundary) : ∃ i:(G).Cell,x.val∈(G).cells i := by
  obtain ⟨s,hs,hx,_⟩:=(G).rootFaceCover x
  obtain ⟨i,hi⟩:=face_in_topCell (G).frameMesh hs
  exact ⟨i,convexHull_mono (by exact_mod_cast hi) hx⟩

theorem enclosedChildIncident (i:Fin (G).count) (x:(G).Boundary) :
    ∃ j:(G).Cell,((G).child i).apply x.val∈(G).cells j := by
  obtain ⟨s,t,hs,ht,hx,_,he⟩:=(G).pairedBoundaryFaces i x
  obtain ⟨j,hj⟩:=face_in_topCell (G).frameMesh ht
  refine ⟨j,convexHull_mono (by exact_mod_cast hj) ?_⟩
  rw [he]; exact ⟨x.val,hx,rfl⟩

/-- Actual trace gauge and evaluation selectors, obtained from the
proved whole-face match, rather than added assumptions. -/
def enclosedPlanarTrace (hα:α∈Icc (0:ℝ) 1) : (G).TraceGeometry where
  anchor := planarAnchor α u η ζ ε hu hu' hsg hr hcov hα
  rootCell := fun x=>(enclosedRootIncident α u η ζ ε hu hu' hsg hr hcov x).choose
  rootIncident := fun x=>(enclosedRootIncident α u η ζ ε hu hu' hsg hr hcov x).choose_spec
  childCell := fun i x=>(enclosedChildIncident α u η ζ ε hu hu' hsg hr hcov i x).choose
  childIncident := fun i x=>(enclosedChildIncident α u η ζ ε hu hu' hsg hr hcov i x).choose_spec
  cellNonempty := by
    intro i
    obtain ⟨a,rfl⟩:=(enclosedFrameCellEquiv α u η ζ ε hu hu' hsg hr hcov).surjective i
    rw [enclosedFrameCell_hull]
    exact ⟨_,(frameBasis α u η ζ ε hsg a).centroid_mem_interior_convexHull⟩
  incidenceConnected := enclosedFrame_incidence_connected α u η ζ ε hu hu' hsg hr hcov

/-- The existing complete nodal trace section is now applied to the
constructed frame. This theorem does not assert spectral expansion. -/
def enclosedPlanarTraceGate (hα:α∈Icc (0:ℝ) 1) (k:ℕ) (hk:0<k) :
    (G).FullTraceGate (enclosedPlanarTrace α u η ζ ε hu hu' hsg hr hcov hα) k :=
  (G).fullTraceGateFromMesh _ k hk

/-- Source-ordered cofinal choice of the complete physical geometry.
The explicit constructor above is available to the spectral calculation
at each admissible tuple. This existence result only certifies geometry
and trace sections, NOT an expanding seed. -/
theorem enclosed_geometry_parameters :
    ∃ A : ℝ, 0 < A ∧ ∀ α, 0<α → α<A →
      ∃ U : ℝ, 0 < U ∧ ∀ u, 0<u → u<U →
        ∃ H : ℝ, 0 < H ∧ ∀ η, 0<η → η<H →
          ∃ Z : ℝ, 0 < Z ∧ ∀ ζ, 0<ζ → ζ<Z →
            ∃ E₀ : ℝ, 0 < E₀ ∧ ∀ ε, 0<ε → ε<E₀ →
              ∃ (geom : PhysicalFrameGeometry 2) (g : geom.TraceGeometry)
                (b : AffineBasis (Fin 3) ℝ (E 2)),
                geom.count=2 ∧ (geom.outer:Set (E 2))=interior (convexHull ℝ (range b)) ∧
                Convex ℝ (closure (geom.outer:Set (E 2))) ∧
                (geom.outer:Set (E 2))=interior (closure (geom.outer:Set (E 2))) ∧
                (∀ i j:geom.Cell, Relation.ReflTransGen (InteriorFacetLink geom.frame geom.cells) i j) ∧
                (∀ i j:geom.CapCell, Relation.ReflTransGen
                  (fun i j=>∃ x,x∈geom.capCells i ∧ x∈geom.capCells j) i j) ∧
                ∀ k:ℕ, 0<k → Nonempty (geom.FullTraceGate g k) := by
  obtain ⟨A,hA,hchoose⟩:=planar_full_geometry_parameters
  refine ⟨A,hA,?_⟩
  intro a ha haA
  obtain ⟨U,hU,huChoose⟩:=hchoose a ha haA
  refine ⟨U,hU,?_⟩
  intro v hv hvU
  obtain ⟨H,hH,hηChoose⟩:=huChoose v hv hvU
  refine ⟨H,hH,?_⟩
  intro e he heH
  obtain ⟨Z,hZ,hζChoose⟩:=hηChoose e he heH
  refine ⟨Z,hZ,?_⟩
  intro z hz hzZ
  obtain ⟨E₀,hE₀,hεChoose⟩:=hζChoose z hz hzZ
  refine ⟨E₀,hE₀,?_⟩
  intro t ht htE
  obtain ⟨hs,ha',hv',he',hz',ht',hco⟩:=hεChoose t ht htE
  have hrat:=ratio_sum_lt_one a v e z t ha (by linarith) hv hv' he he' hz hz' ht (by linarith)
  let geom:=enclosedPlanarFrame a v e z t hv hv' hs hrat hco
  let tr:=enclosedPlanarTrace a v e z t hv hv' hs hrat hco ⟨ha.le,by linarith⟩
  refine ⟨geom,tr,enclosingBasis v hv hv',rfl,rfl,enclosing_convex_closure v hv hv',
    enclosing_actual v hv hv',enclosedFrame_facet_connected a v e z t hv hv' hs hrat hco,
    enclosedCap_incidence_connected a v e z t hv hv' hs hrat hco,?_⟩
  intro k hk
  exact ⟨geom.fullTraceGateFromMesh tr k hk⟩

end RitzPk.PlanarGeometry
