import RitzPk.OrdersV9Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace RitzPk.FitV9.Orders
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public Presentation
open RitzMain.Geometry.AffineInterpolation FixedChart
open scoped Classical Topology RealInnerProductSpace NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
variable (M : MappedMesh Ω)

variable {N₀ : ℕ} {B : Data Ω 1 N₀} {P : BoundaryPresentation Ω 1}
    (h : Smooth B) (F : Refinement B P)

def extension (h : Smooth B) (F : Refinement B P) (q : ℕ) (i : Fin P.count) :
    RegularFaceExtension (P.realization.mesh.T (P.cell i))
      (P.realization.mesh.referenceFace (P.cell i) (P.face i)) q := by
  let g := (P.extension i).map
  let W := {x | ContDiffAt ℝ q g x}
  have ho : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (show ContDiffAt ℝ q g x from hx).eventually
      (fun he => (show (q : ℕ∞) ≠ ⊤ by simp) (WithTop.coe_injective he))
  refine ⟨g,W,ho,?_,fun x hx => (show ContDiffAt ℝ q g x from hx).contDiffWithinAt,
    (P.extension i).agrees⟩
  intro x hx
  change ContDiffAt ℝ q (P.extension i).map x
  rw [F.chart]
  let a := F.part i
  exact (h _ a.mem q _ (a.maps hx)).comp x (aff_smooth a.label).contDiffAt

def raised (h : Smooth B) (F : Refinement B P) (q : ℕ) : BoundaryPresentation Ω q :=
  ⟨P.realization,P.oneSided,P.count,P.count_pos,P.cell,P.face,P.facet,P.cover,extension h F q⟩

def seams (J : P.MixedJoins 1) {q : ℕ} (hq : 1 ≤ q) :
    (raised h F q).MixedJoins q where
  selected := J.selected
  closed := J.closed
  original := J.original
  exact := by
    intro i s hs he j
    obtain ⟨p,hp,hp'⟩ := J.exact i s hs he j
    exact ⟨p,totalDegreeSpace_mono hq hp,hp'⟩
  normal := J.normal
  normalValid := J.normalValid
  normalContinuous := J.normalContinuous

def refinement {R : FixedRealization Ω} (b : BoundaryTraceRefinement P R) (q : ℕ) :
    BoundaryTraceRefinement (raised h F q) R :=
  ⟨b.count,b.positive,b.cell,b.face,b.facet,b.affine,b.referenceInside,b.wholeTrace,b.boundaryCover⟩

end RitzPk.FitV9.Orders
end
