import RitzPk.RouteV9Main
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace RitzPk.FitV9.Orders
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public Presentation
open RitzMain.Geometry.AffineInterpolation FixedChart
open scoped Classical Topology RealInnerProductSpace NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
variable (M : MappedMesh Ω)

def points := Finset.univ.image fun a : Fin M.n × Fin (d+1) => physicalVertex M a.1 a.2
abbrev N := Fintype.card (points M)
abbrev U := E (N M)
def index (i : Fin M.n) (a : Fin (d+1)) : Fin (N M) :=
  Fintype.equivFin (points M) ⟨physicalVertex M i a,Finset.mem_image.mpr ⟨(i,a),Finset.mem_univ _,rfl⟩⟩

theorem index_iff {i j : Fin M.n} {a b : Fin (d+1)} :
    index M i a = index M j b ↔ physicalVertex M i a = physicalVertex M j b := by
  rw [index,index,Equiv.apply_eq_iff_eq,Subtype.mk.injEq]

theorem unique (i : Fin M.n) : Function.Injective (index M i) :=
  fun _ _ h => physicalVertex_injective M i ((index_iff M).mp h)

def labels (i : Fin M.n) (s : Finset (Fin (d+1))) := s.image (index M i)
def lift (i : Fin M.n) := nodal (referenceBasis M i) (vertex ∘ index M i)
def back (i : Fin M.n) : U M →ₗ[ℝ] E d where
  toFun t := ∑ a, t (index M i a) • M.vertices i a
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

theorem up (i : Fin M.n) (a : Fin (d+1)) :
    lift M i (M.vertices i a) = vertex (index M i a) := nodal_vertex _ _ _

theorem down (i : Fin M.n) (a : Fin (d+1)) :
    back M i (vertex (index M i a)) = M.vertices i a := by
  change ∑ b, vertex (index M i a) (index M i b) • M.vertices i b = _
  rw [Finset.sum_eq_single a]
  · simp [vertex,EuclideanSpace.basisFun_apply]
  · intro b _ hb
    simp [vertex,EuclideanSpace.basisFun_apply,(unique M i).ne hb]
  simp

theorem up_image (i : Fin M.n) (s : Finset (Fin (d+1))) :
    lift M i '' M.referenceFace i s = face (labels M i s) := by
  rw [MappedMesh.referenceFace,AffineMap.image_convexHull,← face_hull,labels,Finset.coe_image,
    image_image,image_image]
  congr 2
  funext a
  exact up M i a

theorem recover (i : Fin M.n) (s : Finset (Fin (d+1))) {x : E d} (h : x ∈ M.referenceFace i s) :
    back M i (lift M i x) = x := by
  change ((back M i).toAffineMap.comp (lift M i)) x = AffineMap.id ℝ _ x
  apply AffineMap.eqOn_affineSpan _ (convexHull_subset_affineSpan _ h)
  rintro _ ⟨a,_,rfl⟩
  change back M i (lift M i (M.vertices i a)) = _
  rw [up,down]
  rfl

end RitzPk.FitV9.Orders
end
