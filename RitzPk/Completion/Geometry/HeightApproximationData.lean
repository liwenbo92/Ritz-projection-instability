import RitzPk.Completion.Core.Domains

/-!
Scalar and geometric data for the fixed-proxy height construction.
The errors below are errors of actual functions on the actual proxy
boundary.  A best error is an infimum over the full continuous P1 trace
space of the specified hierarchy, not an independently supplied clock.
No norm convergence or boundary smoothness is inferred from a finite
number of checked nodal surpluses.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

def heightScale (m : ℕ) : ℝ := (1/2 : ℝ)^m

theorem heightScale_pos (m : ℕ) : 0 < heightScale m := by
  exact pow_pos (by norm_num) _

theorem heightScale_succ (m : ℕ) : heightScale (m+1) = heightScale m/2 := by
  simp [heightScale, pow_succ, div_eq_mul_inv]

def HeightError (K : Set (E d)) (f g : E d → ℝ) (e : ℝ) : Prop :=
  ∀ x ∈ K, |f x-g x| ≤ e

def heightDistance (K : Set (E d)) (f g : E d → ℝ) : ℝ :=
  sSup ((fun x => |f x-g x|) '' K)

/-- Continuous physical boundary traces with an affine pullback on each
whole boundary facet of this specific mapped mesh. -/
def BoundaryP1On (M : MappedMesh D) (f : E d → ℝ) : Prop :=
  ContinuousOn f (frontier (D : Set (E d))) ∧
  ∀ i : Fin M.n, ∀ s : Finset (Fin (d+1)), s.card = d →
    M.physicalFace i s ⊆ frontier (D : Set (E d)) →
    ∃ a : E d →ᵃ[ℝ] ℝ, ∀ x ∈ M.referenceFace i s,
      f ((M.T i).forward x) = a x

/-- One fixed compatible regular hierarchy.  Its nodal map is the
actual boundary interpolant: nodal values, full affine trace membership,
reproduction and the barycentric sup contraction are explicit.  These
data are chosen once, before a rough height or an amplifier schedule.
The geometric constructor must supply them, rather than postulate a
desired family of instability witnesses. -/
structure SurfaceP1Hierarchy (D : TopologicalSpace.Opens (E d)) where
  initial : BoundaryRegularRealization D 2
  mesh : ℕ → MappedMesh D
  unchanged : ∀ m, FixedRefinement initial.toFixedRealization (mesh m)
  consecutive : ∀ m, MappedSubdivision (fun _ => 1) (mesh m).T
    (fun _ => 1) (mesh (m+1)).T
  boundary : ∀ m, (mesh m).BoundaryFitted
  (a b shape : ℝ)
  a_pos : 0 < a
  b_pos : 0 < b
  shape_pos : 0 < shape
  sizes : ∀ m i, a*heightScale m ≤ Metric.diam ((mesh m).T i).cell ∧
    Metric.diam ((mesh m).T i).cell ≤ b*heightScale m
  shapes : ∀ m, (mesh m).ShapeBound shape
  nodal : ℕ → (E d → ℝ) → (E d → ℝ)
  nodalValues : ∀ m f i a,
    ((mesh m).T i).forward ((mesh m).vertices i a) ∈ frontier (D : Set (E d)) →
    nodal m f (((mesh m).T i).forward ((mesh m).vertices i a)) =
      f (((mesh m).T i).forward ((mesh m).vertices i a))
  affine : ∀ m f, BoundaryP1On (mesh m) (nodal m f)
  reproduce : ∀ m f, BoundaryP1On (mesh m) f →
    EqOn (nodal m f) f (frontier (D : Set (E d)))
  contraction : ∀ m f g e, 0 ≤ e →
    HeightError (frontier (D : Set (E d))) f g e →
    HeightError (frontier (D : Set (E d))) (nodal m f) (nodal m g) e
  nested : ∀ m f, BoundaryP1On (mesh m) f → BoundaryP1On (mesh (m+1)) f
  converges : ∀ f, ContinuousOn f (frontier (D : Set (E d))) →
    Tendsto (fun m => heightDistance (frontier (D : Set (E d))) f (nodal m f))
      atTop (𝓝 0)

namespace SurfaceP1Hierarchy
variable (Q : SurfaceP1Hierarchy D)

def interpolationError (b : E d → ℝ) (m : ℕ) : ℝ :=
  heightDistance (frontier (D : Set (E d))) b (Q.nodal m b)

def surplus (b : E d → ℝ) (m : ℕ) : ℝ :=
  heightDistance (frontier (D : Set (E d))) (Q.nodal (m+1) b) (Q.nodal m b)

def bestError (b : E d → ℝ) (m : ℕ) : ℝ :=
  sInf {e : ℝ | 0 ≤ e ∧ ∃ v : E d → ℝ,
    BoundaryP1On (Q.mesh m) v ∧ HeightError (frontier (D : Set (E d))) b v e}

def bestWithSafety (b : E d → ℝ) (m : ℕ) : ℝ :=
  Q.bestError b m + (heightScale m)^2

def surplusTail (b : E d → ℝ) (m : ℕ) : ℝ :=
  ∑' r : ℕ, Q.surplus b (m+r)

def PowerRate (_Q : SurfaceP1Hierarchy D) (e : ℕ → ℝ) (s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m, e m ≤ C*(heightScale m)^s

theorem interpolation_error_of_candidate (m : ℕ) (b v : E d → ℝ)
    (hv : BoundaryP1On (Q.mesh m) v) (e : ℝ) (he : 0 ≤ e)
    (herror : HeightError (frontier (D : Set (E d))) b v e) :
    HeightError (frontier (D : Set (E d))) b (Q.nodal m b) (2*e) := by
  intro x hx
  have hq := Q.contraction m b v e he herror x hx
  rw [Q.reproduce m v hv hx] at hq
  calc
    |b x-Q.nodal m b x| = |(b x-v x)+(v x-Q.nodal m b x)| := by congr 1 <;> ring
    _ ≤ |b x-v x|+|v x-Q.nodal m b x| := abs_add_le _ _
    _ ≤ e+e := add_le_add (herror x hx) (by simpa only [abs_sub_comm] using hq)
    _ = 2*e := by ring

end SurfaceP1Hierarchy

end RitzPk.Completion.Geometry
