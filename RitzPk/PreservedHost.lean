import RitzPk.PreservedHostSelection
import RitzPk.Completion.Public.BackgroundSeed
import RitzPk.Completion.Core.AllDegree

/-!
# One physical host, with the original exterior and the ambient estimates

The fixed interior ball precedes the grading pair. At every selected
level the old host is absent, all other old cells survive, the actual
positive source is compactly supported inside the host and the ambient
projection grows. The original contact and approximation theorems apply
to this very same family.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry Set Metric MeasureTheory
open scoped Distributions ENNReal Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {G : AdmissibleRitzBackground Ω} {hΩ : Bornology.IsBounded (Ω : Set (E d))}
  {hd : 2 ≤ d} {ell Λ ν : ℝ}

def SingleHostSelection (P : PreservingBackgroundSupply G hΩ k)
    (x : E d) (R : ℝ) (A : SelectedAffineFamily P.data hd ell Λ ν) : Prop :=
  ∀ J,
    let m := linearLevel A.n0 A.slope J
    let M := backgroundMesh G m
    let N := (P.data.supply.complete m (A.ready J) J).mesh
    closedBall x R ⊆ (backgroundDomain G m : Set (E d)) ∧
    tsupport (A.family.ambientSource J : E d → ℝ) ⊆ ball x R ∧
    ∃ host : simplicialTopCells M.complex,
      simplicialTopCellHull M.complex host ⊆ ball x R ∧
      tsupport (A.family.ambientSource J : E d → ℝ) ⊆
        interior (simplicialTopCellHull M.complex host) ∧
      SingleHost M N host ∧
      ∀ t : simplicialTopCells M.complex, t ≠ host →
        ∃ t' : simplicialTopCells N.complex, t'.val = t.val ∧
          simplicialTopCellHull N.complex t' = simplicialTopCellHull M.complex t

def SingleHostStrong (G : AdmissibleRitzBackground Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hd : 2 ≤ d) (k : ℕ) (ell : ℝ) : Prop :=
  ∃ (P : PreservingBackgroundSupply G hΩ k) (x : E d) (R : ℝ),
    Confined P x R ∧ IsCompact (closedBall x R) ∧ closedBall x R ⊆ (Ω : Set (E d)) ∧
    ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ A : SelectedAffineFamily P.data hd ell Λ ν,
        SingleHostSelection P x R A ∧ A.family.AmbientBounds ∧
        A.family.H01Approximation ∧ A.family.GradientConverges ∧ A.family.H01Converges

theorem SingleHostStrong.background (h : SingleHostStrong G hΩ hd k ell) :
    BackgroundStrong G hΩ hd k ell := by
  obtain ⟨P,_,_,_,_,_,h⟩ := h
  refine ⟨P,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨A,_,_,hA⟩ := h Λ ν hΛ hν
  exact ⟨A,hA⟩

theorem G20_single_host (hd : 2 ≤ d) (G : AdmissibleRitzBackground Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (k : ℕ) (hk : 1 ≤ k)
    (ell : ℝ) (hell : 0 < ell) : SingleHostStrong G hΩ hd k ell := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  obtain ⟨I⟩ := S.canonicalInputs (by omega) hd
  have hp : ∃ (P : PreservingBackgroundSupply G hΩ k) (x : E d) (R : ℝ), Confined P x R := by
    cases d with
    | zero => omega
    | succ n => exact S.single_host_supply (by omega) I hd Ω G hΩ hne
  obtain ⟨P,x,R,hP⟩ := hp
  refine ⟨P,x,R,hP,isCompact_closedBall _ _,hP.2.1 ▸ P.data.inAmbient,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨A,hA⟩ := P.data.select_actual hd ell Λ ν hell hΛ hν
  have haff : A.family.Affine := by
    intro J
    rw [A.stage_eq J]
    trivial
  have happrox := inner_affine_family_approximation Ω k hk hd .nonnegative
    P.data.constants ell Λ ν A.family haff
    (P.selected_compact_exhaustion hd ell Λ ν A)
  have hg := Geometry.gradientConverges_of_H01Approximation A.family happrox
  refine ⟨A,?_,A.family.ambientBounds,happrox,hg,Geometry.H01Converges_of_gradientConverges
    A.family hΩ hg⟩
  intro J
  let m := linearLevel A.n0 A.slope J
  obtain ⟨s,hs,hY⟩ := hP.2.2 m (A.ready J)
  obtain ⟨hc,hsrc⟩ := hY J
  have hsup : tsupport (A.family.ambientSource J : E d → ℝ) ⊆
      interior (simplicialTopCellHull (backgroundMesh G m).complex s) := by
    change tsupport (A.family.source J : E d → ℝ) ⊆ _
    rw [hA J]
    exact hsrc
  exact ⟨hP.2.1 ▸ (P.data.supply.complete m (A.ready J) J).K_interior,
    hsup.trans (interior_subset.trans hs),s,hs,hsup,hc,hc.old⟩

theorem G21_single_host (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty)
    (hC2 : HasOneSidedC2Boundary (Ω : Set (E d))) :
    ∃ G : SmoothRitzBackground Ω, ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      SingleHostStrong G.data hΩ hd k ell := by
  obtain ⟨G⟩ := exists_smoothRitzBackground hd Ω hΩ hne hC2
  exact ⟨G,fun k hk ell hell => G20_single_host hd G.data hΩ hne k hk ell hell⟩

end RitzPk.Completion.Public
