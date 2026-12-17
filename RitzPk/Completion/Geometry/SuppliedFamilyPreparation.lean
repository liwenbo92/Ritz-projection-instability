import RitzPk.Completion.Geometry.UniformFixedGridPreparation

/-!
# The actual prepared realization and its original reference maps

The normalized metric inequalities on the existing dyadic mesh give
finite whole-cell bi-Lipschitz constants, so that same mesh is an actual
FixedRealization. No new mesh, original-chart regularity or local host
certificate is assumed. Composition retains the literal affine reference
maps and therefore every full polynomial degree and fixed geometry degree.

This is lower geometry for supplied-family assembly. It does not construct
an instability insertion or identify any two physical Ritz operators.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open FixedGrid
open scoped Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The cell's actual positive physical diameter converts normalized
bounds into an ordinary finite chart constant. The two terms retain both
directions even when the physical cell is arbitrarily small or large. -/
theorem closedCell_of_normalized (hd : 0<d) (M : MappedMesh Ω)
    {L : ℝ} (hmetric : M.MetricBounds L) (i : Fin M.n) :
    ClosedCellBiLipschitz (M.T i)
      (L*diam (M.T i).cell+L/diam (M.T i).cell) := by
  let h : ℝ := diam (M.T i).cell
  have hh : 0<h := FixedChart.cell_diameter_pos hd M i
  have hL := hmetric.1
  have hC : 0<L*h+L/h := add_pos (mul_pos hL hh) (div_pos hL hh)
  refine ⟨hC,?_⟩
  intro x hx y hy
  have hb := hmetric.2 i x hx y hy
  constructor
  · calc
      dist x y/(L*h+L/h) ≤ dist x y/(L/h) :=
        div_le_div_of_nonneg_left dist_nonneg (div_pos hL hh)
          (le_add_of_nonneg_left (mul_pos hL hh).le)
      _ = (h/L)*dist x y := by field_simp [hL.ne',hh.ne'] <;> ring
      _ ≤ dist ((M.T i).forward x) ((M.T i).forward y) := hb.1
  · exact hb.2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (div_pos hL hh).le) dist_nonneg)

/-- A genuine FixedRealization on the same exact normalized mesh. All
face, map and boundary evidence is the given actual refinement evidence. -/
def realizationOfRefinement (hd : 0<d) (R : FixedRealization Ω)
    (M : MappedMesh Ω) (A : FixedRefinement R M)
    {L : ℝ} (hmetric : M.MetricBounds L) : FixedRealization Ω where
  mesh := M
  faceToFace := A.faceToFace
  compatible := A.compatible
  boundaryFitted := A.boundaryFitted
  chartBound i := L*diam (M.T i).cell+L/diam (M.T i).cell
  chartBiLipschitz := closedCell_of_normalized hd M hmetric

theorem dyadic_metric_exists (hd : 0<d) (R : FixedRealization Ω) :
    ∃ L : ℝ, 0<L ∧ ∀ j, (dyadicMesh R j).MetricBounds L := by
  obtain ⟨a,b,κ,L,ha,hb,hκ,hL,hbounds⟩ := dyadic_uniform_bounds hd R
  exact ⟨L,hL,fun j => (hbounds j).2.1⟩

/-- A finite whole-cell chart bound is chosen once for the same already
constructed hierarchy. Catalogue-uniform normalized bounds remain the
separate, stronger uniform preparation theorem. -/
def dyadicRealization (hd : 0<d) (R : FixedRealization Ω) (j : ℕ) :
    FixedRealization Ω :=
  realizationOfRefinement hd R (dyadicMesh R j) (dyadicFixedRefinement R j)
    ((Classical.choose_spec (dyadic_metric_exists hd R)).2 j)

@[simp] theorem dyadicRealization_mesh (hd : 0<d) (R : FixedRealization Ω) (j : ℕ) :
    (dyadicRealization hd R j).mesh=dyadicMesh R j := rfl

/-- Exact composition, including all boundary points. This is a
refinement between full spaces and does not assert Ritz conjugacy. -/
def composeRefinement (R R' : FixedRealization Ω) (M : MappedMesh Ω)
    (A : FixedRefinement R R'.mesh) (B : FixedRefinement R' M) :
    FixedRefinement R M where
  parent i := A.parent (B.parent i)
  reference i := (A.reference (B.parent i)).comp (B.reference i)
  referenceInto := by
    intro i x hx
    exact A.referenceInto (B.parent i) (B.referenceInto i hx)
  forwardIdentity := by
    intro i x hx
    exact (B.forwardIdentity i hx).trans
      (A.forwardIdentity (B.parent i) (B.referenceInto i hx))
  faceToFace := B.faceToFace
  compatible := B.compatible
  boundaryFitted := B.boundaryFitted

/-- On-reference polynomial geometry survives the exact affine parent
composition. Ambient extensions of the original maps need not be
polynomials. The geometry degree q is independent of the trial degree. -/
theorem refinement_polynomial_geometry {R : FixedRealization Ω}
    {M : MappedMesh Ω} (A : FixedRefinement R M)
    (q : ℕ) (hpoly : R.mesh.PolynomialGeometryOn q) :
    M.PolynomialGeometryOn q := by
  intro i a
  obtain ⟨p,hp,he⟩ := hpoly (A.parent i) a
  refine ⟨fun x => p (A.reference i x),totalDegree_comp_affine hp (A.reference i),?_⟩
  intro x hx
  calc
    (M.T i).forward x a=(R.mesh.T (A.parent i)).forward (A.reference i x) a :=
      congrArg (fun y : E d => y a) (A.forwardIdentity i hx)
    _=p (A.reference i x) := he (A.referenceInto i hx)

theorem dyadic_polynomial_geometry (R : FixedRealization Ω) (q j : ℕ)
    (hpoly : R.mesh.PolynomialGeometryOn q) :
    (dyadicMesh R j).PolynomialGeometryOn q :=
  refinement_polynomial_geometry (dyadicFixedRefinement R j) q hpoly

end RitzPk.Completion.Geometry.SuppliedFamily
