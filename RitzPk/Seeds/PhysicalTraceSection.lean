import RitzPk.Seeds.PhysicalFrame
import RitzPk.Interface.FullNodalExtension
import RitzMain.Geometry.FiniteDomainComplexPurity

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical
variable {d : ℕ}

/-- The verified open-closure purity theorem places every face in a
full cell. This works also for the nonconvex planar parent/frame. -/
theorem face_in_topCell {D : TopologicalSpace.Opens (E d)} (M : BoundaryFittedMesh D)
    {s : Finset (E d)} (hs : s ∈ M.complex.faces) :
    ∃ t : simplicialTopCells M.complex, s ⊆ t.val := by
  obtain ⟨t,ht,hst,hcard⟩ := RitzMain.Geometry.Collar.finite_complex_face_contained_full_face_of_open_closure
    M.complex M.finite_faces (D : Set (E d)) D.isOpen M.carrier_eq hs
  exact ⟨⟨t,ht,by simpa [E,finrank_euclideanSpace_fin] using hcard⟩,hst⟩

namespace ChildSimilarity
/-- Use the actual Euclidean similarity as an affine polynomial map. -/
def affineMap (F : ChildSimilarity d) : E d →ᵃ[ℝ] E d where
  toFun := F.apply
  linear := F.ratio • F.rotation.toLinearEquiv.toLinearMap
  map_vadd' x v := by
    change F.translation+F.ratio • F.rotation (v+x) = F.ratio • F.rotation v+(F.translation+F.ratio • F.rotation x)
    rw [map_add,smul_add]; abel
@[simp] theorem affineMap_apply (F : ChildSimilarity d) (x : E d) : F.affineMap x = F.apply x := rfl
end ChildSimilarity

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ)

/-- Matched root and child faces come from the *same* actual cap face.
Both have containing full frame cells. -/
theorem pairedBoundaryFaces (i : Fin G.count) (x : G.Boundary) :
    ∃ (s t : Finset (E d)), s ∈ G.frameMesh.complex.faces ∧ t ∈ G.frameMesh.complex.faces ∧
      x.val ∈ convexHull ℝ (s : Set (E d)) ∧ convexHull ℝ (s : Set (E d)) ⊆ G.Boundary ∧
      convexHull ℝ (t : Set (E d)) = (G.child i).apply '' convexHull ℝ (s : Set (E d)) := by
  obtain ⟨c,hc,hx,hB⟩ := G.capMesh.boundary_fit x.val x.property
  have hface : convexHull ℝ (c : Set (E d)) ∈ traceFaceSets G.capMesh G.Boundary := ⟨c,hc,rfl,hB⟩
  have hr : convexHull ℝ (c : Set (E d)) ∈ traceFaceSets G.frameMesh G.Boundary := by
    rw [G.rootMatch]; exact hface
  obtain ⟨s,hs,heq,hsub⟩ := hr
  have ht : (G.child i).apply '' convexHull ℝ (c : Set (E d)) ∈
      traceFaceSets G.frameMesh ((G.child i).apply '' G.Boundary) := by
    rw [G.childMatch]; exact ⟨_,hface,rfl⟩
  obtain ⟨t,ht,het,_⟩ := ht
  exact ⟨s,t,hs,ht,heq ▸ hx,(by simpa only [heq] using hsub),
    het.symm.trans (congrArg (fun A => (G.child i).apply '' A) heq)⟩

/-- At least one child exists; hence the same paired-face lemma also
supplies a whole root face at every root point. -/
theorem rootFaceCover (x : G.Boundary) : ∃ s ∈ G.frameMesh.complex.faces,
    x.val ∈ convexHull ℝ (s : Set (E d)) ∧ convexHull ℝ (s : Set (E d)) ⊆ G.Boundary := by
  let i : Fin G.count := ⟨0,G.countPos⟩
  obtain ⟨s,t,hs,ht,hx,hB,he⟩ := G.pairedBoundaryFaces i x
  exact ⟨s,hs,hx,hB⟩

/-- Actual root data, extended by zero off the root boundary. Values of
this arbitrary scalar function are only used as interpolation nodes. -/
def rootData (f : G.Boundary → ℝ) (x : E d) : ℝ := if h : x ∈ G.Boundary then f ⟨x,h⟩ else 0

def rootInterpolant (f : G.Boundary → ℝ) : G.Fields k :=
  globalPkInterpolant (k := k) G.frameMesh.complex (topVertexFinset G.frameMesh.complex) (G.rootData f)

theorem rootInterpolant_linear_add (f h : G.Boundary → ℝ) :
    G.rootInterpolant k (f+h) = G.rootInterpolant k f+G.rootInterpolant k h := by
  classical
  ext s x
  change (∑ a, G.rootData (f+h) (globalLatticeNode _ a) * _) = _
  have he (y : E d) : G.rootData (f+h) y = G.rootData f y+G.rootData h y := by
    unfold rootData; split_ifs <;> simp
  simp_rw [he,add_mul,Finset.sum_add_distrib]; rfl

theorem rootInterpolant_linear_smul (r : ℝ) (f : G.Boundary → ℝ) :
    G.rootInterpolant k (r • f) = r • G.rootInterpolant k f := by
  classical
  ext s x
  have he (y : E d) : G.rootData (r • f) y = r*G.rootData f y := by
    unfold rootData; split_ifs <;> simp
  simp [rootInterpolant,globalPkInterpolant,globalCellInterpolant,he,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

/-- A scalar root datum is admissible when on each literal root face it
has a total-degree polynomial extension to the ambient plane/space.
This is a local condition on actual faces, not a full trace section. -/
def RootFacePolynomial (f : G.Boundary → ℝ) : Prop :=
  ∀ s ∈ G.frameMesh.complex.faces, convexHull ℝ (s : Set (E d)) ⊆ G.Boundary →
    ∃ p : totalDegreeSpace d k, EqOn (G.rootData f) p.val (convexHull ℝ (s : Set (E d)))

/-- Existing gauge fields supply the local polynomial trace condition. -/
theorem rawRoot_facePolynomial (u : G.Gauge g k) : G.RootFacePolynomial k (G.rawRoot g k u) := by
  intro s hs hB
  obtain ⟨t,hst⟩ := face_in_topCell G.frameMesh hs
  refine ⟨u.val.val t,?_⟩
  intro x hx
  rw [rootData,dif_pos (hB hx)]
  exact u.val.property (g.rootCell ⟨x,hB hx⟩) t x (g.rootIncident _) (convexHull_mono (by exact_mod_cast hst) hx)

/-- The geometric matching of whole child faces with the whole cap and
root faces gives the polynomial trace on each paired face. For the
childRange theorem only a covering family of these paired faces is
needed, rather than an unjustified assertion about arbitrary partitions. -/
theorem rootInterpolant_at_paired_face (hk : 0 < k) (f : G.Boundary → ℝ)
    (s : Finset (E d)) (hs : s ∈ G.frameMesh.complex.faces) (hB : convexHull ℝ (s : Set (E d)) ⊆ G.Boundary)
    (p : totalDegreeSpace d k) (hp : EqOn (G.rootData f) p.val (convexHull ℝ (s : Set (E d))))
    (x : G.Boundary) (hx : x.val ∈ convexHull ℝ (s : Set (E d))) :
    ((G.rootInterpolant k f).val (g.rootCell x)).val x.val = f x := by
  obtain ⟨t,hst⟩ := face_in_topCell G.frameMesh hs
  have hsub : (s : Set (E d)) ⊆ t.val := by exact_mod_cast hst
  have he := globalCellInterpolant_face (k := k) G.frameMesh.complex (topVertexFinset G.frameMesh.complex)
    (subset_topVertexFinset _) hk t (s : Set (E d)) hsub (G.rootData f) p hp hx
  calc
    _ = ((G.rootInterpolant k f).val t).val x.val := (G.rootInterpolant k f).property _ _ _ (g.rootIncident x) (convexHull_mono hsub hx)
    _ = p.val x.val := he
    _ = f x := by rw [← hp hx,rootData,dif_pos x.property]

theorem rootInterpolant_at_root (hk : 0 < k) (f : G.Boundary → ℝ)
    (hf : G.RootFacePolynomial k f) (x : G.Boundary) :
    ((G.rootInterpolant k f).val (g.rootCell x)).val x.val = f x := by
  obtain ⟨s,hs,hx,hB⟩ := G.rootFaceCover x
  obtain ⟨p,hp⟩ := hf s hs hB
  exact G.rootInterpolant_at_paired_face g k hk f s hs hB p hp x hx

/-- Root interpolation data vanishes on every child boundary, not only
in the quotient. Use the matching face of the cap at each point. -/
theorem rootInterpolant_zero_child (hk : 0 < k) (f : G.Boundary → ℝ)
    (i : Fin G.count) (x : G.Boundary) :
    ((G.rootInterpolant k f).val (g.childCell i x)).val ((G.child i).apply x.val) = 0 := by
  obtain ⟨s,t,hs,ht,hx,hB,he⟩ := G.pairedBoundaryFaces i x
  have hmem : (G.child i).apply x.val ∈ convexHull ℝ (t : Set (E d)) := by
    rw [he]; exact ⟨_,hx,rfl⟩
  have hzero : EqOn (G.rootData f) 0 (convexHull ℝ (t : Set (E d))) := by
    intro y hy
    rw [he] at hy
    have hi : y ∈ (G.parent : Set (E d)) := G.childInterior i (by
      obtain ⟨z,hz,rfl⟩ := hy
      exact ⟨z,frontier_subset_closure (hB hz),rfl⟩)
    have hy' : y ∉ G.Boundary := by
      intro hh; change y ∈ closure (G.parent : Set (E d)) \ interior (G.parent : Set (E d)) at hh
      exact hh.2 (by simpa [G.parent.isOpen.interior_eq] using hi)
    simp [rootData,hy']
  obtain ⟨T,hst⟩ := face_in_topCell G.frameMesh ht
  have hsub : (t : Set (E d)) ⊆ T.val := by exact_mod_cast hst
  have hp := globalCellInterpolant_face (k := k) G.frameMesh.complex (topVertexFinset G.frameMesh.complex)
    (subset_topVertexFinset _) hk T (t : Set (E d)) hsub (G.rootData f) 0 hzero hmem
  exact ((G.rootInterpolant k f).property _ _ _ (g.childIncident i x) (convexHull_mono hsub hmem)).trans hp

set_option maxHeartbeats 1500000 in
/-- Each actual child quotient trace is reproduced on the root by the
same interpolant. The pulled-back polynomial on a paired child face is
composed with the actual affine similarity, including all trace modes. -/
theorem quotientChild_interpolant_root (hk : 0 < k) (u : G.Gauge g k) (i : Fin G.count) (x : G.Boundary) :
    ((G.rootInterpolant k (G.quotientChild g k i u)).val (g.rootCell x)).val x.val = G.quotientChild g k i u x := by
  obtain ⟨s,t,hs,ht,hx,hB,he⟩ := G.pairedBoundaryFaces i x
  obtain ⟨T,hst⟩ := face_in_topCell G.frameMesh ht
  let p : totalDegreeSpace d k := ⟨fun y => (u.val.val T).val ((G.child i).apply y)-G.rawChild g k i u g.anchor,
    (totalDegreeSpace d k).sub_mem (totalDegree_comp_affine (u.val.val T).property (G.child i).affineMap)
      (const_mem d k _)⟩
  apply G.rootInterpolant_at_paired_face g k hk (G.quotientChild g k i u) s hs hB p _ x hx
  intro y hy
  rw [rootData,dif_pos (hB hy)]
  have hy' : (G.child i).apply y ∈ convexHull ℝ (t : Set (E d)) := by rw [he]; exact ⟨_,hy,rfl⟩
  have hsub : (t : Set (E d)) ⊆ T.val := by exact_mod_cast hst
  change (u.val.val (g.childCell i ⟨y,hB hy⟩)).val ((G.child i).apply y)-_ = _-_
  rw [u.val.property _ _ _ (g.childIncident i _) (convexHull_mono hsub hy')]

/-- An interpolated root datum vanishing at the anchor belongs to the
actual gauge without changing any child trace. -/
def anchoredInterpolant (f : G.Boundary → ℝ) : G.Gauge g k :=
  gaugeSplit (fun _ : G.Cell => k) G.cells (g.rootCell g.anchor) g.anchor.val (G.rootInterpolant k f)

theorem anchoredInterpolant_eq (f : G.Boundary → ℝ)
    (h : ((G.rootInterpolant k f).val (g.rootCell g.anchor)).val g.anchor.val = 0) :
    (G.anchoredInterpolant g k f).val = G.rootInterpolant k f := by
  change G.rootInterpolant k f-constantMatched _ _ _ = _
  rw [show matchedEvaluation _ _ _ _ (G.rootInterpolant k f) = 0 from h,map_zero]
  exact sub_zero (G.rootInterpolant k f)

/-- This replaces the abstract full-trace gate by a candidate producer
using actual geometry and the complete nodal space. Its input is only
the existing physical frame/trace geometry and k≥1. -/
def fullTraceGateFromMesh (hk : 0 < k) : G.FullTraceGate g k where
  childRange := by
    intro i u
    let f := G.quotientChild g k i u
    have hanchor : f g.anchor = 0 := by simp [f,quotientChild]
    have h := (G.quotientChild_interpolant_root g k hk u i g.anchor).trans hanchor
    refine ⟨G.anchoredInterpolant g k f,?_⟩
    funext x
    change ((G.anchoredInterpolant g k f).val.val (g.rootCell x)).val x.val = f x
    rw [G.anchoredInterpolant_eq g k f h]
    exact G.quotientChild_interpolant_root g k hk u i x
  «section» := {
    toFun := fun x => G.anchoredInterpolant g k x.val
    map_add' := by intro x y; unfold anchoredInterpolant; rw [← map_add]; congr 1; exact G.rootInterpolant_linear_add k _ _
    map_smul' := by intro r x; unfold anchoredInterpolant; rw [← map_smul]; congr 1; exact G.rootInterpolant_linear_smul k r _ }
  rootSection := by
    intro x
    obtain ⟨u,hu⟩ := x.property
    have hf : G.RootFacePolynomial k x.val := hu ▸ G.rawRoot_facePolynomial g k u
    have hzero : x.val g.anchor = 0 := by rw [← hu]; exact u.property
    have h := (G.rootInterpolant_at_root g k hk x.val hf g.anchor).trans hzero
    apply Subtype.ext; funext y
    change ((G.anchoredInterpolant g k x.val).val.val (g.rootCell y)).val y.val = x.val y
    rw [G.anchoredInterpolant_eq g k x.val h]
    exact G.rootInterpolant_at_root g k hk x.val hf y
  rawChildZero := by
    intro i x
    obtain ⟨u,hu⟩ := x.property
    have hf : G.RootFacePolynomial k x.val := hu ▸ G.rawRoot_facePolynomial g k u
    have hzero : x.val g.anchor = 0 := by rw [← hu]; exact u.property
    have h := (G.rootInterpolant_at_root g k hk x.val hf g.anchor).trans hzero
    funext y
    change ((G.anchoredInterpolant g k x.val).val.val (g.childCell i y)).val ((G.child i).apply y.val) = 0
    rw [G.anchoredInterpolant_eq g k x.val h]
    exact G.rootInterpolant_zero_child g k hk x.val i y
end PhysicalFrameGeometry
end RitzPk
