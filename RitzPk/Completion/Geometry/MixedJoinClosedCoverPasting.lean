import RitzMain.Realization.FiniteClosedPieceSegmentBound
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.MixedJoin
open Set Filter
open scoped Topology

variable {X Y I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Finite I]

/-- A single derivative is pasted over a finite closed cover, with the
carrier kept in each within-piece derivative. Thus local open graph
neighborhoods need not themselves be closed. -/
theorem hasFDerivWithinAt_of_finite_closed_cover
    (S : Set X) (cells : I → Set X) (f : X → Y) (A : X →L[ℝ] Y)
    (hclosed : ∀ i, IsClosed (cells i)) (hcover : S ⊆ ⋃ i, cells i)
    (x : X)
    (hD : ∀ i, x ∈ cells i → HasFDerivWithinAt f A (S ∩ cells i) x) :
    HasFDerivWithinAt f A S x := by
  apply HasFDerivWithinAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hAll : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ S ∩ cells i →
      ‖f y-f x-A (y-x)‖ ≤ ε*‖y-x‖ := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hx : x ∈ cells i
    · exact eventually_nhdsWithin_iff.mp ((hD i hx).isLittleO.def hε)
    · filter_upwards [(hclosed i).isOpen_compl.mem_nhds hx] with y hy hys
      exact (hy hys.2).elim
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [hAll] with y hy hys
  obtain ⟨i,hyi⟩ := mem_iUnion.mp (hcover hys)
  exact hy i ⟨hys,hyi⟩

/-- Pasting yields an ordinary derivative at every point of an open
carrier. The common derivative is prescribed by matching piece data. -/
theorem hasFDerivAt_of_finite_closed_cover
    (U : Set X) (cells : I → Set X) (f : X → Y) (A : X → X →L[ℝ] Y)
    (hU : IsOpen U) (hclosed : ∀ i, IsClosed (cells i))
    (hcover : U ⊆ ⋃ i, cells i)
    (hD : ∀ x ∈ U, ∀ i, x ∈ cells i →
      HasFDerivWithinAt f (A x) (U ∩ cells i) x) :
    ∀ x ∈ U, HasFDerivAt f (A x) x := by
  intro x hx
  exact (hasFDerivWithinAt_of_finite_closed_cover U cells f (A x)
    hclosed hcover x (hD x hx)).hasFDerivAt (hU.mem_nhds hx)

/-- The analytic C1 pasting step once the actual finite graph pieces
and their common continuous derivative field have been derived. -/
theorem contDiffOn_one_of_finite_closed_cover
    (U : Set X) (cells : I → Set X) (f : X → Y) (A : X → X →L[ℝ] Y)
    (hU : IsOpen U) (hclosed : ∀ i, IsClosed (cells i))
    (hcover : U ⊆ ⋃ i, cells i) (hA : ContinuousOn A U)
    (hD : ∀ x ∈ U, ∀ i, x ∈ cells i →
      HasFDerivWithinAt f (A x) (U ∩ cells i) x) :
    ContDiffOn ℝ 1 f U := by
  apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
    (n := 0) hU.uniqueDiffOn).mpr
  refine ⟨?_,A,contDiffOn_zero.mpr hA,?_⟩
  · intro hzero
    norm_num at hzero
  · intro x hx
    exact hasFDerivWithinAt_of_finite_closed_cover U cells f (A x)
      hclosed hcover x (hD x hx)

end RitzPk.Completion.Geometry.MixedJoin
