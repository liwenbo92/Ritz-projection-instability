import Mathlib

/-! Exact coordinates and a single Euclidean realization. No geometric goodness is assumed. -/
namespace Ritz71

abbrev QPoint := ℚ × ℚ
abbrev E2 := EuclideanSpace ℝ (Fin 2)

def realize (p : QPoint) : E2 := WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

@[simp] theorem realize_zero (p : QPoint) : realize p 0 = (p.1 : ℝ) := rfl
@[simp] theorem realize_one (p : QPoint) : realize p 1 = (p.2 : ℝ) := rfl

theorem realize_injective : Function.Injective realize := by
  intro p q h
  have h0 := congrArg (fun x : E2 => x 0) h
  have h1 := congrArg (fun x : E2 => x 1) h
  simp only [realize_zero, realize_one] at h0 h1
  apply Prod.ext
  · exact_mod_cast h0
  · exact_mod_cast h1

structure QTriangle where
  vertices : Fin 3 → QPoint

namespace QTriangle

def points (T : QTriangle) : Fin 3 → E2 := fun i => realize (T.vertices i)
def carrier (T : QTriangle) : Set E2 := convexHull ℝ (Set.range T.points)
def determinant (T : QTriangle) : ℚ :=
  ((T.vertices 1).1 - (T.vertices 0).1) * ((T.vertices 2).2 - (T.vertices 0).2) -
  ((T.vertices 1).2 - (T.vertices 0).2) * ((T.vertices 2).1 - (T.vertices 0).1)
def Nondegenerate (T : QTriangle) : Prop := T.determinant ≠ 0

def map (f : QPoint → QPoint) (T : QTriangle) : QTriangle := ⟨f ∘ T.vertices⟩

theorem convex_carrier (T : QTriangle) : Convex ℝ T.carrier := convex_convexHull _ _

theorem vertex_mem_carrier (T : QTriangle) (i : Fin 3) : T.points i ∈ T.carrier :=
  subset_convexHull ℝ _ (Set.mem_range_self i)

/-- Full Euclidean diameter, not a surrogate edge maximum. -/
noncomputable def diameter (T : QTriangle) : ℝ := Metric.diam T.carrier
/-- Supremum of radii of genuine open Euclidean balls contained in the closed triangle. -/
noncomputable def metricInradius (T : QTriangle) : ℝ :=
  sSup {r : ℝ | 0 ≤ r ∧ ∃ z : E2, Metric.ball z r ⊆ T.carrier}

end QTriangle

structure QMesh where
  Cell : Type
  cellFintype : Fintype Cell
  cellDecidableEq : DecidableEq Cell
  tri : Cell → QTriangle

instance (M : QMesh) : Fintype M.Cell := M.cellFintype
instance (M : QMesh) : DecidableEq M.Cell := M.cellDecidableEq

def meshCarrier (M : QMesh) : Set E2 := ⋃ c, (M.tri c).carrier

/-- Equality with the hull of the shared vertices forbids overlaps and hanging nodes.
    The cardinality condition excludes two different cells with the same triangle. -/
def CommonFaceIntersection (T U : QTriangle) : Prop :=
  T.carrier ∩ U.carrier =
    convexHull ℝ (Set.range T.points ∩ Set.range U.points) ∧
  (Set.range T.points ∩ Set.range U.points).ncard ≤ 2

structure ConformingTriangulation (Ωclosed : Set E2) (M : QMesh) : Prop where
  nondegenerate : ∀ c, (M.tri c).Nondegenerate
  commonFace : ∀ c d, c ≠ d → CommonFaceIntersection (M.tri c) (M.tri d)
  carrier : meshCarrier M = Ωclosed

def homothety (c : QPoint) (t : ℚ) (p : QPoint) : QPoint :=
  (c.1 + t * p.1, c.2 + t * p.2)

theorem realize_homothety (c : QPoint) (t : ℚ) (p : QPoint) :
    realize (homothety c t p) = realize c + (t : ℝ) • realize p := by
  ext i
  fin_cases i <;> simp [realize, homothety]

end Ritz71
