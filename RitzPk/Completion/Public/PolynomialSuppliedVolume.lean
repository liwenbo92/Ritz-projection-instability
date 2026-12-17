import RitzPk.Completion.Public.PolynomialSingleConstruction
import RitzPk.Completion.Public.PolynomialTaylorTransfer
import RitzPk.Completion.Public.PolynomialTaylorJets
import RitzPk.Completion.Core.AllDegree
import RitzPk.Completion.Public.IntrinsicFixed
import RitzPk.Completion.Geometry.SuppliedNormalizedGeometry

/-!
# Full P03 exit for a reconstructed reference with local Taylor models

This file imports no open polynomial domain producers. In particular
the complete-degree enclosed seed is selected only after the reference,
ambient domain and original seam set. One affine cell in a supplied
regular volume suffices for the identity reconstruction.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry PolynomialHistory PolynomialHistory.NodalImage
open scoped Classical Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {P : BoundaryPresentation Ω q}

def originalTrace (P : BoundaryPresentation Ω q) :
    BoundaryTraceRefinement P P.realization.toRegularRealization.toFixedRealization where
  count _ := 1
  positive _ := Nat.zero_lt_one
  cell a _ := P.cell a
  face a _ := P.face a
  facet a _ := P.facet a
  affine _ _ := AffineMap.id ℝ (E d)
  referenceInside := by
    intro a b
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  wholeTrace := fun a _ _ hx => ((P.extension a).agrees hx).symm
  boundaryCover := by
    intro a
    ext x
    constructor
    · intro hx
      obtain ⟨_,h⟩ := mem_iUnion.mp hx
      exact h
    · exact fun h => mem_iUnion.mpr ⟨(0 : Fin 1),h⟩

def unchangedVolume (P : BoundaryPresentation Ω q)
    (I : AffineRealizationReservoir P.realization.toRegularRealization.toFixedRealization) :
    ReconstructedBoundaryReference P where
  realization := P.realization.toRegularRealization.toFixedRealization
  boundary := originalTrace P
  core := I.reservoir
  coreCompact := I.compact
  coreInterior := I.interior_nonempty
  coreInside := I.inside
  coreAffine := by
    intro i hi
    by_cases he : i = I.host
    · subst i
      exact I.affine
    obtain ⟨x,hx,hi'⟩ := hi
    exact (Set.disjoint_left.mp (SuppliedNormalized.original_exterior_disjoint_interior
      P.realization.toRegularRealization.toFixedRealization I.host i he) hx (I.hostInside hi')).elim

theorem P03_from_taylor (hd : 2 ≤ d) (hq : 1 ≤ q) (hp : P.Holder 1)
    (J : P.MixedJoins q) (T : ReconstructedBoundaryReference P)
    (ht : TaylorCharts T.realization q) :
    ∃ B : TopologicalSpace.Opens (E d), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E d)) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        PolynomialSingleClockStrong T.realization T.core J.selected B q k hd ell := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨B,hΩ,hB,hbuf⟩ := buffer_exists T.realization.mesh.bounded
    have hl := TaylorCharts.localEstimates (T := T) (by omega) hq ht
    refine ⟨B,hΩ,hB,?_⟩
    intro k hk
    obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
    obtain ⟨Z⟩ := single_construction hd hq hp J hl hΩ hB hbuf hk seed
    exact fun _ he => Z.single_strong hq he

/-- A direct entrance which keeps the entire supplied volume, including
the original boundary chart functions and all selected faces. -/
theorem P03_supplied_taylor (hd : 2 ≤ d) (hq : 1 ≤ q) (hp : P.Holder 1)
    (J : P.MixedJoins q) (host : ∃ i, P.realization.mesh.WholeMapAffine i)
    (ht : TaylorCharts P.realization.toRegularRealization.toFixedRealization q) :
    ∃ T : ReconstructedBoundaryReference P, T.realization = P.realization.toRegularRealization.toFixedRealization ∧
    ∃ B : TopologicalSpace.Opens (E d), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E d)) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        PolynomialSingleClockStrong T.realization T.core J.selected B q k hd ell := by
  obtain ⟨i,hi⟩ := host
  obtain ⟨I⟩ := reservoir_of_whole_cell P.realization.toRegularRealization.toFixedRealization i hi
  exact ⟨unchangedVolume P I,rfl,P03_from_taylor hd hq hp J (unchangedVolume P I) ht⟩

/-- Restrict the range of admissible exponents while retaining the
stronger regularity hypotheses used to construct this family. -/
theorem PolynomialSingleClockStrong.restrict_grading
    {B : TopologicalSpace.Opens (E d)} {k : ℕ} {hd : 2 ≤ d} {ell : ℝ}
    {R : FixedRealization Ω} {core seams : Set (E d)}
    (h : PolynomialSingleClockStrong R core seams B q k hd ell)
    (hq : 1 ≤ q) (r : GeometryRegularity) :
    PolynomialStrong R core seams B q k hd ell r := by
  obtain ⟨C,G,hs,hw⟩ := h.forget
  exact ⟨C,G,hs,fun Λ ν hΛ hν => hw Λ ν hΛ (admissibleGrading_gt_one q hq r ν hν)⟩

end RitzPk.Completion.Public
