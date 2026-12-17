import RitzPk.Completion.Core.PolynomialGeometry
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric
open scoped Topology Classical BigOperators

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- One augmented modulus over ALL pieces. Separate good-scale sets for
individual pieces cannot be substituted for this common maximum. -/
def commonBoundaryModulus {q : ℕ} (P : BoundaryPresentation Ω q) (t : ℝ) : ℝ :=
  |t| + sSup {v : ℝ | ∃ i, ∃ x ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
    ∃ y ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i), dist x y ≤ |t| ∧
    v = ‖iteratedFDeriv ℝ q (P.extension i).map x - iteratedFDeriv ℝ q (P.extension i).map y‖}

/-- The qth global derivative is continuous on each actual face because
the regular extension is defined on an open neighborhood of that face. -/
theorem boundaryPresentation_continuousOn_topDerivative {q : ℕ}
    (P : BoundaryPresentation Ω q) (i : Fin P.count) :
    ContinuousOn (iteratedFDeriv ℝ q (P.extension i).map)
      (P.realization.mesh.referenceFace (P.cell i) (P.face i)) := by
  have hwithin : ContinuousOn
      (iteratedFDerivWithin ℝ q (P.extension i).map (P.extension i).neighborhood)
      (P.extension i).neighborhood :=
    (P.extension i).regular.continuousOn_iteratedFDerivWithin le_rfl
      (P.extension i).neighborhood_open.uniqueDiffOn
  have hglobal : ContinuousOn (iteratedFDeriv ℝ q (P.extension i).map)
      (P.extension i).neighborhood :=
    hwithin.congr (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
      (f := (P.extension i).map) q (P.extension i).neighborhood_open).symm
  exact hglobal.mono (P.extension i).contains

/-- A single finite derivative bound over all pieces.  This bound is
used only to justify the supremum in the unchanged common modulus. -/
theorem boundaryPresentation_topDerivative_bounded {q : ℕ}
    (P : BoundaryPresentation Ω q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ x ∈
      P.realization.mesh.referenceFace (P.cell i) (P.face i),
      ‖iteratedFDeriv ℝ q (P.extension i).map x‖ ≤ C := by
  have hpiece : ∀ i : Fin P.count, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈
      P.realization.mesh.referenceFace (P.cell i) (P.face i),
      ‖iteratedFDeriv ℝ q (P.extension i).map x‖ ≤ C := by
    intro i
    have hcompact : IsCompact
        (P.realization.mesh.referenceFace (P.cell i) (P.face i)) := by
      unfold MappedMesh.referenceFace
      exact ((P.face i).finite_toSet.image
        (P.realization.mesh.vertices (P.cell i))).isCompact_convexHull ℝ
    obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
      (boundaryPresentation_continuousOn_topDerivative P i)
    refine ⟨max 0 C, le_max_left _ _, ?_⟩
    intro x hx
    exact (hC x hx).trans (le_max_right _ _)
  choose C hCnonneg hC using hpiece
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => hCnonneg i), ?_⟩
  intro i x hx
  exact (hC i x hx).trans
    (Finset.single_le_sum (fun j _ => hCnonneg j) (Finset.mem_univ i))

/-- Boundedness of the literal set under the common supremum, for every
radius, including zero and the empty-face case. -/
theorem commonBoundaryModulus_oscillation_bddAbove {q : ℕ}
    (P : BoundaryPresentation Ω q) (t : ℝ) :
    BddAbove {v : ℝ | ∃ i, ∃ x ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i),
      ∃ y ∈ P.realization.mesh.referenceFace (P.cell i) (P.face i), dist x y ≤ |t| ∧
      v = ‖iteratedFDeriv ℝ q (P.extension i).map x - iteratedFDeriv ℝ q (P.extension i).map y‖} := by
  obtain ⟨C, hCnonneg, hC⟩ := boundaryPresentation_topDerivative_bounded P
  refine ⟨2*C, ?_⟩
  rintro v ⟨i, x, hx, y, hy, hxy, rfl⟩
  calc
    ‖iteratedFDeriv ℝ q (P.extension i).map x -
        iteratedFDeriv ℝ q (P.extension i).map y‖ ≤
        ‖iteratedFDeriv ℝ q (P.extension i).map x‖ +
        ‖iteratedFDeriv ℝ q (P.extension i).map y‖ := norm_sub_le _ _
    _ ≤ C+C := add_le_add (hC i x hx) (hC i y hy)
    _ = 2*C := by ring

/-- Nonnegativity does not require a nonempty facet; the real supremum
of the empty oscillation set is zero. -/
theorem commonBoundaryModulus_nonneg {q : ℕ}
    (P : BoundaryPresentation Ω q) (t : ℝ) : 0 ≤ commonBoundaryModulus P t := by
  apply add_nonneg (abs_nonneg t)
  apply Real.sSup_nonneg
  rintro v ⟨i, x, hx, y, hy, hxy, rfl⟩
  exact norm_nonneg _

/-- Monotonicity of the unchanged common modulus on nonnegative scales.
Both conditional-supremum boundedness and the empty-set case are handled. -/
theorem commonBoundaryModulus_monotoneOn {q : ℕ}
    (P : BoundaryPresentation Ω q) : MonotoneOn (commonBoundaryModulus P) (Ici 0) := by
  intro s hs t ht hst
  have habs : |s| ≤ |t| := by simpa only [abs_of_nonneg (mem_Ici.mp hs), abs_of_nonneg (mem_Ici.mp ht)] using hst
  unfold commonBoundaryModulus
  apply add_le_add habs
  apply Real.sSup_le
  · rintro v ⟨i, x, hx, y, hy, hxy, rfl⟩
    apply le_csSup (commonBoundaryModulus_oscillation_bddAbove P t)
    exact ⟨i, x, hx, y, hy, hxy.trans habs, rfl⟩
  · apply Real.sSup_nonneg
    rintro v ⟨i, x, hx, y, hy, hxy, rfl⟩
    exact norm_nonneg _

end RitzPk.Completion.Public
