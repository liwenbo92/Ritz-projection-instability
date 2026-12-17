import RitzPk.PresentationSubordinate
import RitzPk.ResolvedDomainTable

/-!
# From the resolved reference domain to a genuine boundary presentation

The high-order extension is the supplied patch composed with its affine
label map. No high-order volume representative is used at this step.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open Completion Completion.Geometry
variable {q g : ℕ} {Ω : TopologicalSpace.Opens (E d)} {B : Data Ω q N}

/-- Actual closed parameter change and a left inverse on the entire
reference facet. Only the original chart determines its higher jets. -/
structure Part (B : Data Ω q N) (S : Set (E d)) (F : E d → E d) where
  σ : Finset (Fin N)
  mem : σ ∈ B.facets
  label : E d →ᵃ[ℝ] E N
  back : E N →ᵃ[ℝ] E d
  left : LeftInvOn back label S
  maps : MapsTo label S (face σ)
  param : EqOn F (B.β ∘ label) S

namespace Part
variable {S : Set (E d)} {T : MappedCell d} (p : Part B S T.forward)

def extension : RegularFaceExtension T S q where
  map := (B.patch p.σ p.mem).map ∘ p.label
  neighborhood := p.label ⁻¹' (B.patch p.σ p.mem).neighborhood
  neighborhood_open := (B.patch p.σ p.mem).isOpen.preimage
    ((aff_smooth p.label (n := 1)).continuous)
  contains := fun _ h => (B.patch p.σ p.mem).contains (p.maps h)
  regular := (B.patch p.σ p.mem).regular.comp (aff_smooth p.label).contDiffOn (fun _ h => h)
  agrees := fun _ h => ((B.patch p.σ p.mem).agrees (p.maps h)).trans (p.param h).symm

theorem holder {α : ℝ} (ha : 0 < α) (h : B.Holder α) :
    TopDerivativeHolder q α p.extension.map S :=
  holder_affine (B.patch p.σ p.mem).isOpen (B.patch p.σ p.mem).contains
    (B.patch p.σ p.mem).regular p.label p.maps ha (h p.σ p.mem)

end Part

structure Refinement (B : Data Ω q N) (P : BoundaryPresentation Ω q) where
  part : ∀ i, Part B (P.realization.mesh.referenceFace (P.cell i) (P.face i))
    (P.realization.mesh.T (P.cell i)).forward
  chart : ∀ i, (P.extension i).map = (B.patch (part i).σ (part i).mem).map ∘ (part i).label
  holder : ∀ α : ℝ, 0 < α → B.Holder α → P.Holder α
  joins : ∀ g : ℕ, ∀ J : B.Joins g, ∃ H : P.MixedJoins g, H.selected = B.β '' carrier J.pieces

namespace Data.Flattening
variable (A : B.Flattening) (R : ResolvedDomain A.D A.tests) (T : ResolvedDomain.FacetTable R.mesh)

theorem reference (i : Fin T.count) :
    (A.realization R).mesh.referenceFace (T.cell i) (T.face i) =
      convexHull ℝ (T.source i : Set (E d)) :=
  T.referenceFace A.nonempty A.F A.image A.lip (A.chart R) i

theorem part_exists (i : Fin T.count) :
    Nonempty (Part B ((A.realization R).mesh.referenceFace (T.cell i) (T.face i))
      ((A.realization R).mesh.T (T.cell i)).forward) := by
  obtain ⟨σ,hσ,a,ha,hm⟩ := A.facet_label R _ (T.source_mem i) (T.source_frontier i)
  obtain ⟨b,hb⟩ := A.branch _ (R.uniform _ (T.source_mem i))
  refine ⟨σ,hσ,a,b,?_,?_,?_⟩
  · rw [A.reference R T i]
    intro x hx
    rw [← ha hx,← hb (mem_image_of_mem (val A.L) hx)]
    have hfix := ((A.frontier_criterion x).mp (T.source_frontier i hx)).2
    rwa [A.comp,Function.comp_apply] at hfix
  · rwa [A.reference R T i]
  · intro x hx
    rw [A.agrees R _ _ hx,Function.comp_apply]
    rw [A.reference R T i] at hx
    rw [← ha hx,A.on_frontier (T.source_frontier i hx)]

def part (i : Fin T.count) :
    Part B ((A.realization R).mesh.referenceFace (T.cell i) (T.face i))
      ((A.realization R).mesh.T (T.cell i)).forward :=
  (A.part_exists R T i).some

def presentation : BoundaryPresentation Ω q where
  realization := A.realization R
  oneSided := B.oneSided
  count := T.count
  count_pos := T.count_pos
  cell := T.cell
  face := T.face
  facet := T.facet
  cover := T.physical_cover A.nonempty A.F A.image A.lip (A.chart R)
  extension := fun i => (A.part R T i).extension

theorem holder {α : ℝ} (ha : 0 < α) (h : B.Holder α) : (A.presentation R T).Holder α :=
  fun i => (A.part R T i).holder ha h

theorem original (J : B.Joins g) :
    ∃ H : Finset (Fin T.count × Finset (Fin (d+1))),
      (∀ a ∈ H, a.2 ⊂ T.face a.1) ∧
      B.β '' carrier J.pieces =
        ⋃ a ∈ H, (A.realization R).mesh.physicalFace (T.cell a.1) a.2 := by
  rw [← A.exact_image (J.subset B)]
  exact T.original A.nonempty A.F A.image A.lip (A.chart R) R.uniform
    (A.preserve J.pieces (J.subset B)) (by rw [A.frontier_eq]; exact image_mono (J.subset B))
    (fun i => A.proper R J _ (T.source_mem i) (T.source_card i))

end Data.Flattening

end RitzPk.Presentation
