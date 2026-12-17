import RitzPk.PresentationTable

/-!
# Preserve the physical selected set and its exact parametrized traces

The same refinement works for every exponent, degree of trace exactness,
and choice of seams. In particular the selection need not be enlarged
by any interior subdivision of an original smooth piece.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open AffineExpressions Completion Completion.Geometry Completion.HighDim.SourceRelative
variable {q g : ℕ} {Ω : TopologicalSpace.Opens (E d)} {B : Data Ω q N}

namespace Data.Flattening

variable (A : B.Flattening) (R : ResolvedDomain A.D A.tests)

variable (T : ResolvedDomain.FacetTable R.mesh)

theorem exact (J : B.Joins g) :
    (A.presentation R T).exactOn g (B.β '' carrier J.pieces) := by
  intro i t ht h j
  let M := (A.realization R).mesh
  change M.physicalFace (T.cell i) t ⊆ _ at h
  by_cases ht' : t.Nonempty
  · obtain ⟨s,hs,_,heq⟩ := ResolvedDomain.lift_source R.mesh A.nonempty A.F A.image A.lip
      (A.chart R) (T.cell i) t ht'
    change M.referenceFace (T.cell i) t = _ at heq
    have hh : M.physicalFace (T.cell i) t = A.F '' M.referenceFace (T.cell i) t :=
      A.actual_face R _ _
    rw [hh,heq,← A.exact_image (J.subset B)] at h
    have hin : convexHull ℝ (s : Set (E d)) ⊆ val A.P '' carrier J.pieces := by
      intro x hx
      obtain ⟨y,hy,he⟩ := h (mem_image_of_mem A.F hx)
      exact (A.F.injective he) ▸ hy
    obtain ⟨p,hp,hp'⟩ := A.exact_trace R J s hs hin j
    refine ⟨p,hp,?_⟩
    intro x hx
    change x ∈ M.referenceFace (T.cell i) t at hx
    have ht'' : (t : Set (Fin (d+1))) ⊆ (T.face i : Set (Fin (d+1))) := ht.1
    have hx' : x ∈ M.referenceFace (T.cell i) (T.face i) :=
      convexHull_mono (image_mono ht'') hx
    have hf : ((A.presentation R T).extension i).map x = A.F x :=
      (((A.presentation R T).extension i).agrees hx').trans (A.agrees R _ _ hx')
    exact (congrArg (fun y : E d => y j) hf).trans (hp' (heq ▸ hx))
  · rw [Finset.not_nonempty_iff_eq_empty.mp ht'] at *
    refine ⟨0,Submodule.zero_mem _,?_⟩
    simp [MappedMesh.referenceFace]

theorem joins (J : B.Joins g) :
    ∃ H : (A.presentation R T).MixedJoins g, H.selected = B.β '' carrier J.pieces := by
  have hc := (carrier_compact J.pieces).image_of_continuousOn (B.continuous.mono (J.subset B))
  refine ⟨⟨B.β '' carrier J.pieces,hc.isClosed,A.original R T J,A.exact R T J,
    J.normal,J.valid,J.continuous⟩,rfl⟩

def refinement : Refinement B (A.presentation R T) where
  part := A.part R T
  chart := fun _ => rfl
  holder := fun _ => A.holder R T
  joins := fun _ => A.joins R T

end Data.Flattening

/-- A boundary-only presentation suffices. All choices, including the
physical volume mesh, are made before any tests on the original seams. -/
theorem realize (hd : 2 ≤ d) (hq : 1 ≤ q) (B : Data Ω q N) :
    ∃ P : BoundaryPresentation Ω q, Nonempty (Refinement B P) := by
  obtain ⟨A⟩ := B.flatten (by omega) hq
  obtain ⟨R⟩ := A.resolve hd
  obtain ⟨T⟩ := ResolvedDomain.nonempty_facetTable R.mesh hd A.nonempty A.regular
  exact ⟨A.presentation R T,⟨A.refinement R T⟩⟩

theorem Refinement.below_one {P : BoundaryPresentation Ω q} (H : Refinement B P)
    (h : B.HolderBelowOne) : P.HolderBelowOne := fun α ha hα => H.holder α ha (h α ha hα)

theorem realize_joins (hd : 2 ≤ d) (hq : 1 ≤ q) (B : Data Ω q N) (h : B.HolderBelowOne)
    (J : B.Joins g) :
    ∃ P : BoundaryPresentation Ω q, Nonempty (Refinement B P) ∧ P.HolderBelowOne ∧
      ∃ H : P.MixedJoins g, H.selected = B.β '' carrier J.pieces := by
  obtain ⟨P,⟨F⟩⟩ := realize hd hq B
  exact ⟨P,⟨F⟩,F.below_one h,F.joins g J⟩

end RitzPk.Presentation
