import RitzPk.ClosedV9Main
import RitzPk.Completion.Core.AffineHierarchy
import RitzPk.Completion.Geometry.StaircaseSimplex
import RitzPk.ResolvedDomainFacets
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Steps
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter
open Completion Geometry.Staircase
open scoped Classical Topology NNReal
variable {d : ℕ} {O : TopologicalSpace.Opens (E d)}

local instance ord : LinearOrder (E d) := linearOrderOfSTO WellOrderingRel
variable {M : BoundaryFittedMesh O} {s t : Finset (E d)}

def pts (s : Finset (E d)) (p : s) := range (vertex (fun i : s => i.val) p)

def piece (s : Finset (E d)) (p : s) := convexHull ℝ (pts s p)

theorem verts (s : Finset (E d)) : range (fun i : s => i.val) = (s : Set (E d)) := by
  ext x
  exact ⟨by rintro ⟨i,rfl⟩; exact i.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩

theorem cover (s : Finset (E d)) :
    (⋃ p, piece s p) = convexHull ℝ (s : Set (E d)) ×ˢ Icc (0:ℝ) 1 := by
  simpa only [piece,pts,verts] using hull_cover (fun i : s => i.val)

theorem meet (hs : s ∈ M.complex.faces) (ht : t ∈ M.complex.faces) (p : s) (q : t) :
    piece s p ∩ piece t q = convexHull ℝ (pts s p ∩ pts t q) := by
  let e : ↥(s ∩ t) ↪o s := OrderEmbedding.ofStrictMono
    (fun i => ⟨i.val,(Finset.mem_inter.mp i.property).1⟩) (fun _ _ h => h)
  let f : ↥(s ∩ t) ↪o t := OrderEmbedding.ofStrictMono
    (fun i => ⟨i.val,(Finset.mem_inter.mp i.property).2⟩) (fun _ _ h => h)
  apply hull_inter_of_common_face (M.complex.indep hs) (M.complex.indep ht) e f (fun _ => rfl)
  change _ = convexHull ℝ (range (fun i : ↥(s ∩ t) => i.val))
  rw [verts,verts,verts,Finset.coe_inter]
  exact M.complex.convexHull_inter_convexHull hs ht

theorem project (p : s) : Prod.fst '' piece s p = convexHull ℝ (s : Set (E d)) := by
  change (LinearMap.fst ℝ (E d) ℝ) '' convexHull ℝ (pts s p) = _
  rw [LinearMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    cases i with
    | none => exact p.property
    | some i => exact i.property
  intro hx
  let i : s := ⟨x,hx⟩
  exact ⟨_,⟨some i,rfl⟩,rfl⟩

theorem size (M : BoundaryFittedMesh O) (h : ℝ)
    (hc : ∀ t, diam (simplicialTopCellHull M.complex t) ≤ h)
    (hs : s ∈ M.complex.faces) {x y : E d} (hx : x ∈ convexHull ℝ (s : Set (E d)))
    (hy : y ∈ convexHull ℝ (s : Set (E d))) : dist x y ≤ h := by
  obtain ⟨t,ht⟩ := face_in_topCell M hs
  have hl : convexHull ℝ (s : Set (E d)) ⊆ simplicialTopCellHull M.complex t :=
    convexHull_mono (show (s : Set (E d)) ⊆ (t.val : Set (E d)) from ht)
  exact (dist_le_diam_of_mem (t.val.finite_toSet.isCompact_convexHull ℝ).isBounded
    (hl hx) (hl hy)).trans (hc t)

end RitzPk.FitV9.Tube.Steps
end
