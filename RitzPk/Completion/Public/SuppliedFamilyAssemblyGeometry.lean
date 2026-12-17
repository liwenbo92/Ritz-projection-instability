import RitzPk.Completion.Public.SuppliedDyadicPreparation
import RitzPk.Completion.Geometry.SuppliedFamilyPreparation
import RitzPk.Completion.Geometry.SuppliedFamilyBoundary

/-!
# Actual one-host insertion on the prescribed dyadic preparation

The original RefiningCompletion is filled from the already constructed
dyadic mesh and an actual reference filling on one of its cells. Both
real mesh extrema, all original charts, whole boundary facets and every
full Pk inclusion refer to that same returned mesh. Its final complete
refinement to the original catalogue member is also constructed.

The reference filling is explicit input data in this composition lemma;
no instability certificate is inferred from it. M08--M10 still need the
uniform normalized H10 host, actual physical certificate transport and
quantitative source/minimum budgets on this same replacement.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Set Metric
open RitzMain.Analysis.ScaleSelection Geometry.FixedGrid
open scoped Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

section Single
variable (hd : 2≤d) (R : FixedRealization Ω) (r : ℕ)
  (host : Fin (dyadicMesh R r).n)
  (N : BoundaryFittedMesh (Geometry.FixedHost.referenceOpen (dyadicMesh R r) host))
  (hboundary : simplexBoundaryComplex (Geometry.FixedChart.referenceBasis
    (dyadicMesh R r) host)≤N.complex)

/-- The host replacement acts on the exact prescribed dyadic mesh. Its
outside cells retain their actual charts literally. -/
def dyadicReplacement : OneHostReplacement (dyadicMesh R r) :=
  Geometry.FixedHost.oneHostReplacement
    (Geometry.SuppliedFamily.dyadicRealization (by omega) R r) host N hd hboundary

theorem dyadicReplacement_polynomial (q : ℕ) (hpoly : R.mesh.PolynomialGeometryOn q) :
    (dyadicReplacement hd R r host N hboundary).mesh.PolynomialGeometryOn q :=
  (dyadicReplacement hd R r host N hboundary).preserves_polynomial_geometry q
    (Geometry.SuppliedFamily.dyadic_polynomial_geometry R q r hpoly)

/-- The complete original reference-parent maps are composed, not merely
the physical carriers. This result retains the fixed geometry degree and
full trial spaces at every k, including degrees not used by the source. -/
def finalRefinement : FixedRefinement R
    (dyadicReplacement hd R r host N hboundary).mesh :=
  Geometry.SuppliedFamily.composeRefinement R
    (Geometry.SuppliedFamily.dyadicRealization (by omega) R r)
    (dyadicReplacement hd R r host N hboundary).mesh
    (dyadicFixedRefinement R r)
    (Geometry.FixedHost.fixedRefinement
      (Geometry.SuppliedFamily.dyadicRealization (by omega) R r) host N hboundary)

/-- These two numerical inputs are the actual proven preparation bounds,
not requested final grading or source conclusions. The constructor fills
every original RefiningCompletion field on the same literal mesh. -/
def completion {a b : ℝ}
    (hmin : a*dyadic r*R.mesh.minDiameter≤(dyadicMesh R r).minDiameter)
    (hmax : (dyadicMesh R r).maxDiameter≤b*dyadic r*R.mesh.maxDiameter) :
    RefiningCompletion R r a b where
  prepared := dyadicMesh R r
  restriction := dyadicFixedRefinement R r
  maximum := hmax
  minimum := hmin
  replace := dyadicReplacement hd R r host N hboundary

@[simp] theorem completion_prepared {a b : ℝ}
    (hmin : a*dyadic r*R.mesh.minDiameter≤(dyadicMesh R r).minDiameter)
    (hmax : (dyadicMesh R r).maxDiameter≤b*dyadic r*R.mesh.maxDiameter) :
    (completion hd R r host N hboundary hmin hmax).prepared=dyadicMesh R r := rfl

@[simp] theorem completion_finalMesh {a b : ℝ}
    (hmin : a*dyadic r*R.mesh.minDiameter≤(dyadicMesh R r).minDiameter)
    (hmax : (dyadicMesh R r).maxDiameter≤b*dyadic r*R.mesh.maxDiameter) :
    (completion hd R r host N hboundary hmin hmax).finalMesh=
      Geometry.FixedHost.mesh (Geometry.SuppliedFamily.dyadicRealization (by omega) R r)
        host N := rfl

theorem completion_polynomial {a b : ℝ}
    (hmin : a*dyadic r*R.mesh.minDiameter≤(dyadicMesh R r).minDiameter)
    (hmax : (dyadicMesh R r).maxDiameter≤b*dyadic r*R.mesh.maxDiameter)
    (q : ℕ) (hpoly : R.mesh.PolynomialGeometryOn q) :
    (completion hd R r host N hboundary hmin hmax).finalMesh.PolynomialGeometryOn q :=
  dyadicReplacement_polynomial hd R r host N hboundary q hpoly

end Single

/-- Common preparation constants precede all original members, levels,
selected hosts and actual reference fillings. The existential completion
is constructed by the function above, retaining all original fields. -/
theorem uniform_completion_geometry_exists (hd : 2≤d)
    (B : MappedCatalogue Ω) (normalized : B.GloballyNormalized) :
    ∃ a b κp Lp : ℝ, 0<a ∧ 0<b ∧ 0<κp ∧ 0<Lp ∧
      ∀ i r, (dyadicMesh (B.realization i) r).ShapeBound κp ∧
        (dyadicMesh (B.realization i) r).MetricBounds Lp ∧
        ∀ (host : Fin (dyadicMesh (B.realization i) r).n)
          (N : BoundaryFittedMesh (Geometry.FixedHost.referenceOpen
            (dyadicMesh (B.realization i) r) host)),
          simplexBoundaryComplex (Geometry.FixedChart.referenceBasis
            (dyadicMesh (B.realization i) r) host)≤N.complex →
          ∃ P : RefiningCompletion (B.realization i) r a b,
            P.prepared=dyadicMesh (B.realization i) r ∧
            P.finalMesh=Geometry.FixedHost.mesh
              (Geometry.SuppliedFamily.dyadicRealization (by omega) (B.realization i) r)
              host N ∧
            Nonempty (FixedRefinement (B.realization i) P.finalMesh) ∧
            (∀ k, ((B.realization i).mesh.pkStage k).V≤(P.finalMesh.pkStage k).V) ∧
            (∀ q, (B.realization i).mesh.PolynomialGeometryOn q →
              P.finalMesh.PolynomialGeometryOn q) := by
  obtain ⟨L,hL,hmetric⟩ := normalized
  obtain ⟨a,b,κp,Lp,ha,hb,hκp,hLp,hprep⟩ :=
    exists_uniform_dyadic_refinements (by omega : 0<d) L B.shape hL B.shape_pos
  refine ⟨a,b,κp,Lp,ha,hb,hκp,hLp,?_⟩
  intro i r
  have hp := (hprep Ω (B.realization i) (hmetric i) (B.shapes i) r).2
  have hmin : a*dyadic r*(B.realization i).mesh.minDiameter≤
      (dyadicMesh (B.realization i) r).minDiameter := by
    simpa only [dyadic,one_div] using hp.2.2.1
  have hmax : (dyadicMesh (B.realization i) r).maxDiameter≤
      b*dyadic r*(B.realization i).mesh.maxDiameter := by
    simpa only [dyadic,one_div] using hp.2.2.2
  refine ⟨hp.1,hp.2.1,?_⟩
  intro host N hboundary
  let P := completion hd (B.realization i) r host N hboundary hmin hmax
  exact ⟨P,rfl,rfl,⟨finalRefinement hd (B.realization i) r host N hboundary⟩,
    P.original_space_le,fun q hq => completion_polynomial hd (B.realization i) r
      host N hboundary hmin hmax q hq⟩

end RitzPk.Completion.Public.SuppliedFamily
