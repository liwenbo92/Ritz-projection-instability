import RitzPk.PresentationFlattening
import RitzPk.ResolvedDomainCarrier
import RitzPk.Completion.Geometry.CellwiseLift

/-!
# The reference open set and the original boundary strata

No new boundary is inferred from a polyhedral hull. We take the actual
inverse image by an ambient homeomorphism. Its frontier and every original
closed subcomplex are resolved by the same comparisons.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open AffineExpressions Completion.HighDim.SourceRelative Completion.Geometry

variable {q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {B : Data Ω q N}

theorem aff_apply (A : E d →ᵃ[ℝ] E N) (x : E d) : A x = A.linear x + A 0 := by
  simpa only [vadd_eq_add,add_zero] using! A.map_vadd (0:E d) x

theorem aff_smooth (A : E d →ᵃ[ℝ] E N) {n : WithTop ℕ∞} :
    ContDiff ℝ n (A : E d → E N) := by
  rw [show (A : E d → E N) = fun x => A.linear.toContinuousLinearMap x + A 0 from
    funext (aff_apply A)]
  exact A.linear.toContinuousLinearMap.contDiff.add contDiff_const

namespace Data.Flattening
variable (A : B.Flattening)

def D : TopologicalSpace.Opens (E d) :=
  ⟨A.F.symm '' (Ω : Set (E d)),A.F.symm.isOpenMap _ Ω.isOpen⟩

theorem image : A.F '' (A.D : Set (E d)) = (Ω : Set (E d)) :=
  FaithfulLift.image_symm (Ω := Ω) (D := A.D) A.F.symm rfl

theorem nonempty : (A.D : Set (E d)).Nonempty := B.nonempty.image A.F.symm

theorem bounded : Bornology.IsBounded (A.D : Set (E d)) := A.inv.isBounded_image B.bounded

theorem regular : (A.D : Set (E d)) = interior (closure (A.D : Set (E d))) :=
  CellwiseLift.regular_image A.F.symm rfl B.regular

theorem restores {z : E N} (hz : z ∈ carrier B.facets) : A.F (val A.P z) = B.β z := by
  rw [A.eq,A.comp,Function.comp_apply,A.left hz,A.trace hz]
  abel

theorem frontier_eq :
    frontier (A.D : Set (E d)) = val A.P '' carrier B.facets := by
  change frontier (A.F.symm '' (Ω : Set (E d))) = _
  rw [← A.F.symm.image_frontier,← B.image,image_image]
  apply Set.image_congr
  intro z hz
  rw [← A.restores hz,A.F.symm_apply_apply]

theorem criterion {S : Set (E N)} (hS : S ⊆ carrier B.facets) (x : E d) :
    x ∈ val A.P '' S ↔ val A.L x ∈ S ∧ val A.Q x = x := by
  rw [A.comp,Function.comp_apply]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [A.left (hS hz)]
    exact ⟨hz,rfl⟩
  · exact fun h => ⟨_,h.1,h.2⟩

theorem frontier_criterion (x : E d) :
    x ∈ frontier (A.D : Set (E d)) ↔ val A.L x ∈ carrier B.facets ∧ val A.Q x = x := by
  rw [A.frontier_eq]
  exact A.criterion Subset.rfl x

theorem on_frontier {x : E d} (hx : x ∈ frontier (A.D : Set (E d))) :
    A.F x = B.β (val A.L x) := by
  rw [A.frontier_eq] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  rw [A.restores hz,A.left hz]

theorem exact_image {S : Set (E N)} (hS : S ⊆ carrier B.facets) :
    A.F '' (val A.P '' S) = B.β '' S := by
  rw [image_image]
  exact image_congr (fun _ h => A.restores (hS h))

theorem preserve (K : Finset (Finset (Fin N))) (hK : carrier K ⊆ carrier B.facets)
    (x : E d) (hx : x ∈ val A.P '' carrier K) (y : E d) (h : PreservesComparisons A.tests x y) :
    y ∈ val A.P '' carrier K := by
  obtain ⟨hl,hq⟩ := (A.criterion hK x).mp hx
  exact (A.criterion hK y).mpr ⟨A.sign.carriers h K hl,A.sign.fixed x y h hq⟩

theorem resolve (hd : 2 ≤ d) : Nonempty (ResolvedDomain A.D A.tests) := by
  apply ResolvedDomain.exists_resolved hd A.D A.bounded A.regular
  rw [A.frontier_eq]
  exact A.preserve B.facets Subset.rfl

variable (R : ResolvedDomain A.D A.tests)

theorem affine_labels (s) (hs : s ∈ R.mesh.complex.faces) :
    ∃ α : E d →ᵃ[ℝ] E N, EqOn (val A.L) α (convexHull ℝ (s : Set (E d))) :=
  affine_val A.L (fun q hq => R.uniform s hs q (A.sign.labels hq))

theorem affine_comp (s) (hs : s ∈ R.mesh.complex.faces) :
    ∃ α : E d →ᵃ[ℝ] E d, EqOn (val A.Q) α (convexHull ℝ (s : Set (E d))) :=
  affine_val A.Q (fun q hq => R.uniform s hs q (A.sign.composite hq))

def chart (s : simplicialTopCells R.mesh.complex) :
    CellwiseLift.Chart 1 A.F (simplicialTopCellHull R.mesh.complex s) :=
  let a := A.affine_labels R _ s.property.1
  let b := A.affine_comp R _ s.property.1
  { g := fun x => x + (A.G (a.choose x) - b.choose x)
    U := univ
    isOpen := isOpen_univ
    contains := subset_univ _
    regular := (contDiff_id.add ((A.smooth.comp (aff_smooth a.choose)).sub
      (aff_smooth b.choose))).contDiffOn
    agrees := fun x hx => by rw [A.eq,a.choose_spec hx,b.choose_spec hx] }

def realization : Completion.BoundaryRegularRealization Ω 1 :=
  CellwiseLift.build R.mesh A.nonempty A.F A.image A.lip A.inv (A.chart R) le_rfl B.regular

end Data.Flattening

end RitzPk.Presentation
