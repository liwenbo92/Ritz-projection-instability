import RitzPk.Completion.HighDim.PacketFrameAssembly
import RitzPk.Completion.Core.FacetPathsCover
import RitzPk.Interface.PhysicalCapCells
import RitzMain.Realization.AdmissibleRitzBackground

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.PacketPacking
open scoped Classical

/-- Every fitted full cell has a genuine nonempty Euclidean interior. -/
theorem fitted_topCell_interior_nonempty {d : ℕ}
    {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D)
    (i : simplicialTopCells M.complex) :
    (interior (simplicialTopCellHull M.complex i)).Nonempty := by
  change (interior (convexHull ℝ (i.val : Set (E d)))).Nonempty
  rw [← range_physicalTopCellBasis M.complex i]
  exact affineBasisHull_interior_nonempty (physicalTopCellBasis M.complex i)

/-- The complete point-incidence graph of a finite fitted mesh of a
connected open domain is connected.  No skeleton deletion or
unjustified full-facet adjacency is used here. -/
theorem fitted_topCell_incidence_connected {d : ℕ}
    {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D)
    (hD : IsPreconnected (D : Set (E d))) :
    ∀ i j : simplicialTopCells M.complex, Relation.ReflTransGen
      (fun i j => ∃ x, x ∈ simplicialTopCellHull M.complex i ∧
        x ∈ simplicialTopCellHull M.complex j) i j := by
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite _ M.finite_faces).fintype
  apply RitzPk.Completion.facetPath_of_preconnected_finite_closed_cover
    (D : Set (E d)) (simplicialTopCellHull M.complex) _ hD
  · intro i
    exact (simplicialTopCellHull_isCompact M.complex i).isClosed
  · exact simplicialTopCellHull_cover D M.complex M.finite_faces M.carrier_eq
  · intro i
    obtain ⟨x,hx⟩ := fitted_topCell_interior_nonempty M i
    exact ⟨x,M.interior_fit i hx,interior_subset hx⟩
  · intro i j hij
    obtain ⟨x,_hxD,hxi,hxj⟩ := hij
    exact Relation.ReflTransGen.single ⟨x,hxi,hxj⟩

/-- Complete boundary-face matching supplies actual incident top cells
at every root and child point of a physical frame. -/
def traceGeometryOfPhysicalFrame {d : ℕ} (H : PhysicalFrameGeometry d)
    (hd : 0 < d) : H.TraceGeometry := by
  have hbounded : Bornology.IsBounded (H.parent : Set (E d)) :=
    H.outerBounded.subset (subset_closure.trans H.parentCompactInOuter)
  have hanchor := bounded_open_frontier_nonempty hd H.parent hbounded H.parentNonempty
  have hroot (x : H.Boundary) : ∃ i : H.Cell, x.val ∈ H.cells i := by
    obtain ⟨s,hs,hx,_hB⟩ := H.rootFaceCover x
    obtain ⟨i,hi⟩ := face_in_topCell H.frameMesh hs
    exact ⟨i,convexHull_mono (by exact_mod_cast hi) hx⟩
  have hchild (j : Fin H.count) (x : H.Boundary) :
      ∃ i : H.Cell, (H.child j).apply x.val ∈ H.cells i := by
    obtain ⟨s,t,_hs,ht,hx,_hB,he⟩ := H.pairedBoundaryFaces j x
    obtain ⟨i,hi⟩ := face_in_topCell H.frameMesh ht
    refine ⟨i,convexHull_mono (by exact_mod_cast hi) ?_⟩
    rw [he]
    exact ⟨x.val,hx,rfl⟩
  exact {
    anchor := ⟨hanchor.choose,hanchor.choose_spec⟩
    rootCell := fun x => (hroot x).choose
    rootIncident := fun x => (hroot x).choose_spec
    childCell := fun j x => (hchild j x).choose
    childIncident := fun j x => (hchild j x).choose_spec
    cellNonempty := fitted_topCell_interior_nonempty H.frameMesh
    incidenceConnected := fitted_topCell_incidence_connected H.frameMesh H.frameConnected.2 }

end RitzPk.Completion.HighDim

namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev
open scoped Classical

variable {n M : ℕ} (hp : 0 < n) (hlarge : 100*100^n < M)

include hlarge hp in
/-- Moving the last tangential coordinate to -2 cannot enter the closed
notch: a point on that segment with last coordinate at least 2 would
force the original point into the same notch.  A second segment then
stays strictly on the other side of the notch. -/
theorem rootOpen_join_lower {x : Ambient n} (hx : x ∈ rootOpen n M) :
    JoinedIn (rootOpen n M) x ((0 : Z n),(-1 : ℝ)) := by
  let a : Ambient n := (Function.update x.1 (Fin.last n) (-2),x.2)
  have hxB : x ∈ outerBox n M := ⟨hx.1,abs_lt.mpr hx.2.1⟩
  have haB : a ∈ outerBox n M := by
    refine ⟨?_,abs_lt.mpr hx.2.1⟩
    intro j
    by_cases hj : j = Fin.last n
    · subst j
      norm_num [a,Function.update_self,parentWidth,halfWidth_last]
    · simpa [a,hj] using hx.1 j
  have hxa : segment ℝ x a ⊆ rootOpen n M := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t,ht,rfl⟩
    rw [AffineMap.lineMap_apply_module]
    let w : Ambient n := (1-t) • x+t • a
    have hwB : w ∈ outerBox n M := outerBox_convex n M hxB haB
      (by linarith [ht.2]) ht.1 (by ring)
    have hws : w.2=x.2 := by
      change (1-t)*x.2+t*x.2=x.2
      ring
    have hprefix (j : Fin n) : w.1 j.castSucc=x.1 j.castSucc := by
      have hj : j.castSucc ≠ Fin.last n := Fin.castSucc_ne_last j
      change (1-t)*x.1 j.castSucc+t*(Function.update x.1 (Fin.last n) (-2)) j.castSucc=_
      rw [Function.update_of_ne hj]
      ring
    refine ⟨hwB.1,abs_lt.mp hwB.2,?_⟩
    rintro ⟨hn,hs⟩
    apply hx.2.2
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro j
      rw [← hprefix j]; exact hn.1 j
    · have hwlast : 2 ≤ (1-t)*x.1 (Fin.last n)+t*(-2) := by
        simpa only [w,a,Prod.smul_fst,Prod.fst_add,Pi.smul_apply,
          Pi.add_apply,smul_eq_mul,Function.update_self] using hn.2.1
      by_contra! hlast
      have hlt := (convex_Iio (2 : ℝ)) hlast (by norm_num : (-2 : ℝ) < 2)
        (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)
      exact (not_lt_of_ge hwlast) hlt
    · have h := hx.1 (Fin.last n)
      rw [parentWidth,halfWidth_last] at h
      exact (le_abs_self _).trans h.le
    · change w.2 ∈ Icc (0 : ℝ) 1 at hs
      rwa [hws] at hs
  have hb : ((0 : Z n),(-1 : ℝ)) ∈ rootOpen n M := root_lower_point hp hlarge
  have hbB : ((0 : Z n),(-1 : ℝ)) ∈ outerBox n M :=
    ⟨hb.1,abs_lt.mpr hb.2.1⟩
  have hab : segment ℝ a ((0 : Z n),(-1 : ℝ)) ⊆ rootOpen n M := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨t,ht,rfl⟩
    rw [AffineMap.lineMap_apply_module]
    have hwB := outerBox_convex n M haB hbB
      (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (by ring : 1-t+t=1)
    refine ⟨hwB.1,abs_lt.mp hwB.2,?_⟩
    rintro ⟨hn,_hs⟩
    have hlast : ((1-t) • a+t • ((0 : Z n),(-1 : ℝ))).1 (Fin.last n) < 2 := by
      simp only [a,Prod.smul_fst,Prod.fst_add,Pi.smul_apply,Pi.add_apply,
        smul_eq_mul,Function.update_self,Pi.zero_apply]
      nlinarith [ht.2]
    exact (not_lt_of_ge hn.2.1) hlast
  exact (JoinedIn.of_segment_subset hxa).trans (JoinedIn.of_segment_subset hab)

include hlarge hp in
theorem rootOpen_pathConnected : IsPathConnected (rootOpen n M) := by
  rw [isPathConnected_iff]
  refine ⟨⟨(0,-1),root_lower_point hp hlarge⟩,?_⟩
  intro x hx y hy
  exact (rootOpen_join_lower hp hlarge hx).trans (rootOpen_join_lower hp hlarge hy).symm

end RitzPk.PacketPacking

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.PacketPacking
open scoped Classical

namespace PacketGeometry
variable {n k : ℕ} {p : PacketParameters (n+2) k} (G : PacketGeometry p)

theorem parent_connected : IsConnected (G.parent : Set (E (n+2))) := by
  rw [← G.parent_join_image]
  exact ((rootOpen_pathConnected p.packing_dimension p.packing_large).image
    (coordHomeomorph n).symm.continuous).isConnected

end PacketGeometry

namespace PreparedPacketShear
variable {n k : ℕ} {p : PacketParameters (n+2) k} {G : PacketGeometry p}
  (S : PreparedPacketShear G) (C : CompletedPacketCollar S.mesh)

def traceGeometry : (S.physicalGeometry C).TraceGeometry :=
  traceGeometryOfPhysicalFrame (S.physicalGeometry C) (by omega)

def traceGate : (S.physicalGeometry C).FullTraceGate (S.traceGeometry C) k :=
  (S.physicalGeometry C).fullTraceGateFromMesh (S.traceGeometry C) k
    (by have := p.degree; omega)

private theorem finiteMeshSubmodule {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (U : Submodule ℝ V) : FiniteDimensional ℝ U := by
  infer_instance

theorem physicalGauge_finite :
    FiniteDimensional ℝ ((S.physicalGeometry C).Gauge (S.traceGeometry C) k) := by
  letI := matchedLocalPk_finiteDimensional
    (fun _ : (S.physicalGeometry C).Cell => k) (S.physicalGeometry C).cells
  exact finiteMeshSubmodule (V := (S.physicalGeometry C).Fields k)
    ((S.physicalGeometry C).Gauge (S.traceGeometry C) k)

theorem physicalTrace_finite :
    FiniteDimensional ℝ ((S.physicalGeometry C).Trace (S.traceGeometry C) k) := by
  letI := S.physicalGauge_finite C
  unfold PhysicalFrameGeometry.Trace
  infer_instance

/-- The cap is the original matched cap, with paths proved in the
original parent rather than inherited from the sheared frame. -/
theorem cap_incidence_connected :
    ∀ i j : (S.physicalGeometry C).CapCell, Relation.ReflTransGen
      (fun i j => ∃ x, x ∈ (S.physicalGeometry C).capCells i ∧
        x ∈ (S.physicalGeometry C).capCells j) i j :=
  fitted_topCell_incidence_connected S.capMesh G.parent_connected.2

end PreparedPacketShear
end RitzPk.Completion.HighDim
