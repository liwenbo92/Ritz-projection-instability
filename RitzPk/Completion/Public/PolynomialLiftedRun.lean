import RitzPk.Completion.Public.PolynomialStageNormals
import RitzPk.Completion.Public.PolynomialConstruction
import RitzPk.Completion.Public.PersistentSeedMetrics

/-! From inserted, nested reference stages to the public moving history.
All file-local scale losses are explicit. The correspondence of indices
is the identity even though both the parameter domain and the chosen
inverse representative have changed. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry PersistentFixed FaithfulLift Set Metric MeasureTheory
open scoped Classical NNReal Topology

variable {d p q : ℕ} {D : TopologicalSpace.Opens (E d)}
  {U : FixedRealization D} {P : BoundaryPresentation D p}

def DerivativeBounds (Y : Stage U q) (F I : ℕ → ℝ) : Prop :=
  (∀ j, 1 ≤ j → j ≤ q → ∀ i x, x ∈ (Y.mesh.T i).refCell →
    ‖iteratedFDeriv ℝ j (Y.mesh.T i).forward x‖ ≤ F j * diam (Y.mesh.T i).cell ^ j) ∧
  (∀ j, 1 ≤ j → j ≤ q+1 → ∀ i x, x ∈ (Y.mesh.T i).cell →
    ‖iteratedFDeriv ℝ j (Y.mesh.T i).inverse x‖ ≤ I j * diam (Y.mesh.T i).cell ^ (-(j : ℝ)))

structure Controlled (J : P.MixedJoins q) (G : PolynomialGeometryConstants)
    (B : TopologicalSpace.Opens (E d)) (Y : Stage U q) : Prop where
  inside : Y.domain ≤ B
  exactSeams : ∀ x ∈ J.selected, Y.home x = x
  charts : HasUniformLipschitzBoundary (Y.domain : Set (E d)) G.chartRadius G.chartSlope
  normalized : Y.mesh.MetricBounds G.normalized
  value : ∀ x, dist (Y.home x) x ≤ G.comparison * Y.mesh.maxDiameter^(q+1)
  secant : ∀ x y, dist (Y.home x-x) (Y.home y-y) ≤
    G.comparison * Y.mesh.maxDiameter^q * dist x y
  normals : NormalControl J Y (G.comparison * Y.mesh.maxDiameter^q)
  derivatives : DerivativeBounds Y G.forward G.inverse

theorem fixes_core {u : ℕ} (T : ReconstructedBoundaryReference P) (S : RawSubdivision T.realization)
    (Y : Stage S.realization u) {x : E d} (hx : x ∈ T.core) : Y.home x = x := by
  have hx' := subset_closure (T.coreInside hx)
  rw [S.mesh.cover] at hx'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
  obtain ⟨a,ha⟩ := T.coreAffine (S.parent i) ⟨x,S.physical_subset i hi,hx⟩
  refine Y.toMotion.fixed i ?_ hi
  refine ⟨a,?_⟩
  change EqOn (S.mesh.T i).forward a (S.mesh.T i).refCell
  rw [S.forward_eq]
  exact ha.mono (S.referenceInto i)

section Run
variable {n k s g : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {p₀ : ℕ} {P₀ : BoundaryPresentation Ω p₀}
  {T : ReconstructedBoundaryReference P₀} {H : PersistentHistoryConstants (n+1) k}
  {A : Calibration H B} {err : ℝ → ℝ} {W : Levels q err s g}
  {G : PolynomialGeometryConstants} {κ : ℝ}

def retain {j m : ℕ} {K : ℝ≥0} {R : FixedRealization Ω}
    (L : RetainedPatch A j m R.mesh R.mesh (Equiv.refl _)) (Y : Stage R q K) :
    RetainedPatch A j m R.mesh Y.mesh (Equiv.refl _) where
  center := L.center
  body := L.body
  embed := L.embed
  sourceCell := L.sourceCell
  targetCell t := (Y.toMotion.retained (L.embed t) (L.affine t)).1.trans (L.sourceCell t)
  affine t := (Y.toMotion.retained (L.embed t) (L.affine t)).2

/-- The bounds below only concern the unlifted grid. They are given
before choosing the extension of the interpolated displacement. -/
structure Sizes (X : SeedGrid.ReferenceRun T.realization A W.m W.r) (κ : ℝ) : Prop where
  lift : H.liftLower = 1/2
  distortion : A.shape = 2 * (2 * FixedChart.commonChartBound T.realization)^2 * κ
  shape : ∀ j, RefShape (X.raw j).mesh κ
  maximum : ∀ j,
    2 * H.coarseLower * dyadic (W.m j) ≤ (X.raw j).mesh.maxDiameter ∧
    2 * (X.raw j).mesh.maxDiameter ≤ H.coarseUpper * dyadic (W.m j)
  boundary : ∀ j i, (((X.raw j).mesh.T i).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty →
    2 * H.boundaryLower * dyadic (W.r j) ≤ diam ((X.raw j).mesh.T i).cell ∧
    2 * diam ((X.raw j).mesh.T i).cell ≤ H.boundaryUpper * dyadic (W.r j)

set_option maxHeartbeats 1200000 in
def makeRun (hd : 2 ≤ n+1) (hs : A.support ⊆ T.core) (hκ : 0 < κ)
    (X : SeedGrid.ReferenceRun T.realization A W.m W.r)
    (sz : Sizes (T := T) (W := W) X κ)
    (Y : ∀ j, Stage (X.raw j).realization q) (hin : ∀ j, (Y j).domain ≤ B) :
    GeometricRun Ω A W := by
  have fix (j : ℕ) (x : E (n+1)) (hx : x ∈ A.support) : (Y j).home x = x :=
    fixes_core T (X.raw j) (Y j) (hs hx)
  exact {
    domain := fun j => (Y j).domain
    mesh := fun j => (Y j).mesh
    inner := hin
    supportInside := fun j x hx => ⟨x,T.coreInside (hs hx),fix j x hx⟩
    shape := by
      intro j
      rw [sz.distortion]
      exact (Y j).toMotion.shape (by omega) hκ (sz.shape j)
        (FixedChart.commonChartBound_pos T.realization)
        (fun i => FixedChart.chartBound_le_common T.realization ((X.raw j).parent i))
    faces := fun j => (Y j).conforms.1
    reference := fun j => (X.raw j).mesh
    transitions := X.transitions
    ledger := X.ledger
    physicalCell := fun _ => Equiv.refl _
    physicalCellLower := by
      intro j i
      rw [sz.lift]
      change 1/2 * diam ((X.raw j).mesh.T i).cell ≤ diam ((Y j).raw.T i).cell
      linarith only [show diam ((X.raw j).mesh.T i).cell ≤ 2 * diam ((Y j).raw.T i).cell from
        ((Y j).toMotion.diam_bounds i).1]
    boundaryWitness := fun j => (Y j).boundary_witness (by omega)
    boundary := by
      intro j i hi
      obtain ⟨h₁,h₂⟩ := sz.boundary j i (((Y j).toMotion.boundary_iff i).mp hi)
      have hb : diam ((X.raw j).mesh.T i).cell ≤ 2 * diam ((Y j).mesh.T i).cell ∧
          diam ((Y j).mesh.T i).cell ≤ 2 * diam ((X.raw j).mesh.T i).cell :=
        (Y j).toMotion.diam_bounds i
      exact ⟨by linarith only [h₁,hb.1],hb.2.trans h₂⟩
    maximum := by
      intro j
      have hb : (X.raw j).mesh.maxDiameter ≤ 2 * (Y j).mesh.maxDiameter ∧
          (Y j).mesh.maxDiameter ≤ 2 * (X.raw j).mesh.maxDiameter := (Y j).maximum
      exact ⟨by linarith only [(sz.maximum j).1,hb.1],hb.2.trans (sz.maximum j).2⟩
    patch := fun j => retain (R := (X.raw j).realization) (X.patch j) (Y j)
    inserted := X.inserted
    wrapper := X.wrapper }

set_option maxHeartbeats 1200000 in
theorem comparison_on_run {J : P₀.MixedJoins q} (hd : 2 ≤ n+1) (hΩ : Ω ≤ B) (hB : Bornology.IsBounded (B : Set (E (n+1))))
    (hs : A.support ⊆ T.core) (hκ : 0 < κ) (hc : graphCost (n+1) 2 ≤ G.transport)
    (X : SeedGrid.ReferenceRun T.realization A W.m W.r)
    (sz : Sizes (T := T) (W := W) X κ)
    (Y : ∀ j, Stage (X.raw j).realization q) (hy : ∀ j, Controlled J G B (Y j)) :
    ∃ Q : ChartComparison
        ((makeRun (T := T) (W := W) hd hs hκ X sz Y (fun j => (hy j).inside)).history hd)
        T.realization J.selected G, ∀ j, (Q.chart j).home = (Y j).home := by
  have fix (j : ℕ) (x : E (n+1)) (hx : x ∈ A.support) : (Y j).home x = x :=
    fixes_core T (X.raw j) (Y j) (hs hx)
  let Z := makeRun (T := T) (W := W) hd hs hκ X sz Y (fun j => (hy j).inside)
  let Q : ChartComparison (Z.history hd) T.realization J.selected G := {
    ambientContains := hΩ
    bounded := hB
    raw := X.raw
    actual := fun _ => rfl
    κ := κ
    κ_pos := hκ
    referenceShape := sz.shape
    K := 2
    cost := hc
    chart := fun j => (Y j).lift
    compatible := fun j => (Y j).conforms
    polynomial := fun j => (Y j).polynomial
    regularCell := fun j => (Y j).regular
    regularInverse := fun j => (Y j).inverse
    supportOriginal := hs.trans T.coreInside
    supportFixed := fix
    seamsClosed := J.closed
    seamsFixed := fun j => (hy j).exactSeams
    boundaryNodes := fun j => (Y j).boundary_nodes
    commonCharts := fun j => (hy j).charts
    normalized := fun j => (hy j).normalized
    displacement := fun j => (hy j).value
    lipschitz := fun j => (hy j).secant
    normals := by
      intro j
      obtain ⟨S,hS,h⟩ := (hy j).normals
      refine ⟨S,hS,?_⟩
      intro x hx
      dsimp only
      intro hy'
      obtain ⟨v,hv,hm,hp⟩ := h x hx hy'
      refine ⟨J.normal x,v,J.normalValid x hx,hv,hm,?_⟩
      intro p hpf hnear
      exact ⟨J.normal p,hp p hpf hnear⟩
    forwardDerivatives := fun l hl hl' j => (hy j).derivatives.1 l hl hl'
    inverseDerivatives := fun l hl hl' j => (hy j).derivatives.2 l hl hl' }

  exact ⟨Q,fun j => rfl⟩

set_option maxHeartbeats 1200000 in
theorem assemble {J : P₀.MixedJoins q} (hd : 2 ≤ n+1) (hΩ : Ω ≤ B) (hB : Bornology.IsBounded (B : Set (E (n+1))))
    (hs : A.support ⊆ T.core) (hκ : 0 < κ) (hc : graphCost (n+1) 2 ≤ G.transport)
    (X : SeedGrid.ReferenceRun T.realization A W.m W.r)
    (sz : Sizes (T := T) (W := W) X κ)
    (Y : ∀ j, Stage (X.raw j).realization q) (hy : ∀ j, Controlled J G B (Y j)) :
    ∃ Z : GeometricRun Ω A W, Z.Separated ∧
      Nonempty (ChartComparison (Z.history hd) T.realization J.selected G) := by
  obtain ⟨Q,_⟩ := comparison_on_run (G := G) (J := J) (T := T) (W := W)
    hd hΩ hB hs hκ hc X sz Y hy
  exact ⟨makeRun (T := T) (W := W) hd hs hκ X sz Y (fun j => (hy j).inside),X.separated,⟨Q⟩⟩

end Run
end RitzPk.Completion.Public.PolynomialHistory.NodalImage
