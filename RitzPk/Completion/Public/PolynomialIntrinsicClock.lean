import RitzPk.Completion.Public.PolynomialSuppliedVolume
import RitzPk.Completion.Public.PolynomialTaylorExistence

/-!
# The top-Lipschitz one-clock theorem with and without supplied charts

The first theorem takes a reconstructed volume, with derivatives of its
literal forward maps. The second uses the original volume. The last one
constructs that volume from intrinsic C^{q,1} data via the gauge level.
All indices refer to the same physical meshes in the supplied stages.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry PolynomialHistory PolynomialHistory.NodalImage
open scoped Classical Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {P : BoundaryPresentation Ω q}

def TopVolume (R : FixedRealization Ω) (q : ℕ) : Prop :=
  (∀ i, Nonempty (RegularCellExtension (R.mesh.T i) q)) ∧
  ∀ i, TopDerivativeHolder q 1 (R.mesh.T i).forward (R.mesh.T i).refCell

theorem TopVolume.taylor {R : FixedRealization Ω} (hq : 1 ≤ q)
    (h : TopVolume R q) : TaylorCharts R q := by
  have hc (i : Fin R.mesh.n) (x : E d) (hx : x ∈ (R.mesh.T i).refCell) :
      ContDiffAt ℝ q (R.mesh.T i).forward x := by
    obtain ⟨G⟩ := h.1 i
    exact G.regular.contDiffAt (G.neighborhood_open.mem_nhds (G.contains hx))
  exact taylorCharts_of_jets (R := R) hq hc h.2 (fun i => PolynomialJets.of_contDiffAt (hc i))

theorem P03_from_volume (hd : 2 ≤ d) (hq : 1 ≤ q) (hp : P.Holder 1)
    (J : P.MixedJoins q) (T : ReconstructedBoundaryReference P)
    (ht : TopVolume T.realization q) :
    ∃ B : TopologicalSpace.Opens (E d), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E d)) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        PolynomialSingleClockStrong T.realization T.core J.selected B q k hd ell :=
  P03_from_taylor hd hq hp J T (ht.taylor hq)

/-- Arbitrary original mixed joins. Retain the supplied volume and the
original parametric boundary, without first changing to a gauge domain. -/
theorem P03_supplied_volume (hd : 2 ≤ d) (hq : 1 ≤ q) (hp : P.Holder 1)
    (J : P.MixedJoins q) (host : ∃ i, P.realization.mesh.WholeMapAffine i)
    (ht : TopVolume P.realization.toRegularRealization.toFixedRealization q) :
    ∃ T : ReconstructedBoundaryReference P, T.realization = P.realization.toRegularRealization.toFixedRealization ∧
    ∃ B : TopologicalSpace.Opens (E d), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E d)) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        PolynomialSingleClockStrong T.realization T.core J.selected B q k hd ell :=
  P03_supplied_taylor hd hq hp J host (ht.taylor hq)

/-- Intrinsic top-Lipschitz boundary, empty selected seam. There is no
assumption about a supplied finite element family or a given volume.
Use the same regular construction for the normals and the volume. -/
theorem P03_intrinsic_single_clock (hd : 2 ≤ d) (q : ℕ) (hq : 1 ≤ q)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (hne : (Ω : Set (E d)).Nonempty) (h : HasIntrinsicHolderBoundary Ω q 1) :
    ∃ P : BoundaryPresentation Ω q, P.Holder 1 ∧
    ∃ J : P.MixedJoins q, J.selected = ∅ ∧
    ∃ T : ReconstructedBoundaryReference P, T.realization = P.realization.toRegularRealization.toFixedRealization ∧
    ∃ B : TopologicalSpace.Opens (E d), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E d)) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
        PolynomialSingleClockStrong T.realization T.core J.selected B q k hd ell := by
  have hr : HasOneSidedRegularBoundary (Ω : Set (E d)) q := by
    intro z hz
    obtain ⟨G,hG,_⟩ := h z hz
    exact ⟨G,hG⟩
  obtain ⟨A⟩ := P18.roughGauge_exists (by omega : 0 < d) hΩ hne
    (P18.regular_lipschitz (Ω := Ω) hq hr)
  obtain ⟨B⟩ := A.level_exists
  obtain ⟨P,hhost,hreg,⟨J,hJ⟩,hvol⟩ := B.regular_presentation_with_volume hd hq hΩ hne hr
  obtain ⟨hp,ht⟩ := hvol 1 zero_lt_one le_rfl h
  exact ⟨P,hp,J,hJ,P03_supplied_volume hd hq hp J hhost ⟨hreg,ht⟩⟩

end RitzPk.Completion.Public
