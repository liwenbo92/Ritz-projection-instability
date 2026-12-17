import RitzPk.PresentationExpressions
import RitzPk.Completion.Geometry.GridInterpolationC1
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Lipschitz-small approximation on an enclosing simplex

The grid is allowed to depend on the component. Simultaneous affine
pieces will instead be recovered by resolving the resulting expressions.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open AffineExpressions LabelExtension RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.AffineInterpolation RitzMain.Analysis.ScaleSelection
open Completion.Geometry.P18

theorem scalar_grid [NeZero N] (a : AffineBasis (Fin (N+1)) ℝ (E N))
    (ρ : E N → ℝ) (hρ : ContDiff ℝ 1 ρ) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ (p : E N → ℝ) (L : ℝ≥0), Polyhedral (affineBasisHull a) p ∧
      LipschitzOnWith L p (affineBasisHull a) ∧ LipschitzOnWith ε (p - ρ) (affineBasisHull a) := by
  obtain ⟨m,_,herr,_⟩ := GridInterpolation.c1_on_simplex a ρ hρ ε hε 1 one_pos
  let K := enclosingDyadicGrid a m
  let A := affineBasisHull a
  have hfinite := enclosingDyadicGrid_finite a m
  letI : Fintype (simplicialTopCells K) := (simplicialTopCells_finite K hfinite).fintype
  let T := simplicialTopCellHull K
  let p := simplicialNodalInterpolant K ρ
  have hA : Convex ℝ A := convex_convexHull ℝ _
  have hcover : A = ⋃ s, T s := physicalCellHulls_cover_convex_carrier K hfinite hA
    (affineBasisHull_interior_nonempty a) (enclosingDyadicGrid_space a m)
  obtain ⟨L,hL⟩ := hρ.contDiffOn.exists_lipschitzOnWith (by norm_num) hA (affineBasisHull_isCompact a)
  refine ⟨p,ε+L,?_,?_,herr⟩
  · apply polyhedral_of_affine p (range T) (finite_range _) (hcover.trans (sUnion_range T).symm)
    rintro _ ⟨s,rfl⟩
    exact ⟨⟨s.val,rfl⟩,_,simplicialNodalInterpolant_on_cell K ρ s⟩
  · have he : (p - ρ) + ρ = p := sub_add_cancel _ _
    have ht : LipschitzOnWith (ε+L) ((p - ρ) + ρ) A := herr.add hL
    rwa [he] at ht

def AffineExtension (N : ℕ) : Prop :=
  ∀ (S : Set (E N)) (f : E N → ℝ) (L : ℝ≥0),
    Polyhedral S f → LipschitzOnWith L f S → ∃ a : Expr (E N), EqOn a.eval f S

theorem scalar_approx [NeZero N] (extend : AffineExtension N)
    (a : AffineBasis (Fin (N+1)) ℝ (E N)) (ρ : E N → ℝ) (hρ : ContDiff ℝ 1 ρ)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ e : Expr (E N), LipschitzOnWith ε (ρ - e.eval) (affineBasisHull a) := by
  obtain ⟨p,L,hp,hL,herr⟩ := scalar_grid a ρ hρ ε hε
  obtain ⟨e,he⟩ := extend _ p L hp hL
  refine ⟨e,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [Pi.sub_apply,Pi.sub_apply,he hx,he hy,← neg_sub (p x),← neg_sub (p y),dist_neg_neg]
  exact herr.dist_le_mul x hx y hy

theorem vector_approx [NeZero N] (hd : 0 < d) (extend : AffineExtension N)
    (G : E N → E d) (hG : ContDiff ℝ 1 G) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ p : Family N d, LipschitzOnWith ε (G - val p) (cube N) := by
  obtain ⟨a,ha⟩ := exists_simplex_enclosing_bounded (cube N) (cube_bounded N)
  have hd' : 0 < (d : ℝ≥0) := by positivity
  choose p hp using fun i : Fin d =>
    scalar_approx extend a (fun z => G z i) ((scalar_smooth i).comp hG) (ε/d) (div_pos hε hd')
  have h : LipschitzOnWith (d*(ε/d)) (G - val p) (affineBasisHull a) :=
    lip_coords (fun i => hp i)
  rw [mul_div_cancel₀ _ hd'.ne'] at h
  exact ⟨p,h.mono (ha.trans interior_subset)⟩

end RitzPk.Presentation
