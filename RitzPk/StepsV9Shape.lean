import RitzPk.StepsV9Grid
import RitzPk.StepsV9Core
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Steps
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter
open Completion Geometry.Staircase
open scoped Classical Topology NNReal
variable {d : ℕ} {O : TopologicalSpace.Opens (E d)}

variable {M : BoundaryFittedMesh O} {s t : Finset (E d)}
variable {r h : ℝ} {i j : ℕ}
variable {m : ℕ}

open AffineExpressions
def refineCore {tests : Finset (Form (E d) × Form (E d))}
    (R : ResolvedDomain O tests) (H : AffineHierarchy O R.mesh) (m : ℕ) :
    ResolvedDomain O tests where
  mesh := H.mesh m
  uniform s hs q hq := by
    obtain ⟨t,ht⟩ := face_in_topCell (H.mesh m) hs
    let V := H.initialSubdivision m
    have a : convexHull ℝ (s : Set (E d)) ⊆ simplicialTopCellHull R.mesh.complex (V.parent t) :=
      (convexHull_mono (show (s : Set (E d)) ⊆ (t.val : Set (E d)) from ht)).trans (V.subset t)
    rcases R.uniform _ (V.parent t).property.1 q hq with h|h
    · exact .inl fun x hx => h x (a hx)
    exact .inr fun x hx => h x (a hx)

namespace Tile
variable (U : Tile M m)

theorem finite : Finite (Tile M m) := by
  letI := M.finite_faces.fintype
  let f : Tile M m → Σ s : M.complex.faces, s.val × Fin (2^m) :=
    fun W => ⟨⟨W.face,W.mem⟩,W.pivot,W.row⟩
  apply Finite.of_injective f
  rintro ⟨s,hs,_,_,p,i⟩ ⟨t,ht,_,_,q,j⟩ h
  simp only [f,Sigma.mk.injEq,Subtype.mk.injEq] at h
  obtain ⟨rfl,h⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (eq_of_heq h)
  rfl

theorem simplex (hr : 0 < r) :
    ∃ v : Option U.face → E d × ℝ, AffineIndependent ℝ v ∧
      Fintype.card (Option U.face) = d+1 ∧ U.nodes r = range v ∧
      U.cell r = convexHull ℝ (range v) := by
  letI : LinearOrder (E d) := ord
  let f := shift (d := d) r (r*dyadic m) U.row
  have hf := (vertex_independent (M.complex.indep U.mem) U.pivot).map' f
    (one r (mul_pos hr (dyadic_pos m)) _)
  refine ⟨_,hf,by simp [U.dim],?_,?_⟩
  · rw [range_comp]; rfl
  unfold cell slab piece
  rw [AffineMap.image_convexHull,range_comp]; rfl

theorem projection (r : ℝ) :
    Prod.fst '' U.cell r = convexHull ℝ (U.face : Set (E d)) := by
  unfold cell slab
  rw [image_image]
  exact project U.pivot

theorem vertical (r : ℝ) :
    (U.pivot.val,(U.row.val:ℝ)*(r*dyadic m)-r) ∈ U.cell r ∧
    (U.pivot.val,((U.row.val:ℝ)+1)*(r*dyadic m)-r) ∈ U.cell r := by
  constructor
  · refine ⟨(U.pivot.val,0),subset_convexHull ℝ _ ⟨some U.pivot,?_⟩,?_⟩
    · simp [vertex]
    change (_,((U.row.val:ℝ)+0)*(r*dyadic m)-r) = _
    rw [add_zero]
  exact ⟨(U.pivot.val,1),subset_convexHull ℝ _ ⟨none,rfl⟩,rfl⟩

theorem width (hr : 0 < r) {b : ℝ}
    (hc : ∀ t, diam (simplicialTopCellHull M.complex t) ≤ b*dyadic m)
    {x y : E d × ℝ} (hx : x ∈ U.cell r) (hy : y ∈ U.cell r) :
    dist x y ≤ max b r * dyadic m := by
  obtain ⟨⟨x,u⟩,hx,rfl⟩ := hx
  obtain ⟨⟨y,v⟩,hy,rfl⟩ := hy
  obtain ⟨a,hu,hu'⟩ := band U.pivot hx
  obtain ⟨e,hv,hv'⟩ := band U.pivot hy
  have hh := mul_pos hr (dyadic_pos m)
  rw [Prod.dist_eq,Real.dist_eq,max_mul_of_nonneg _ _ (dyadic_pos m).le]
  apply max_le_max (size M _ hc U.mem a e)
  change |((U.row.val:ℝ)+u)*(r*dyadic m)-r-(((U.row.val:ℝ)+v)*(r*dyadic m)-r)| ≤ _
  rw [abs_le]
  constructor <;> nlinarith

end Tile
end RitzPk.FitV9.Tube.Steps
end
