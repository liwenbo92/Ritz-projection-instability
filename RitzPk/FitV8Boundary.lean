import RitzPk.FitV8Bridge
import RitzPk.FitV8Normals
import RitzPk.PinnedHistory
import RitzPk.FitV8Row
import RitzPk.FitV8Cells
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev Geometry.PersistentReference
open Inputs Set Filter MeasureTheory
open scoped Classical Distributions Topology ENNReal

variable {n q : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R} {P : BoundaryPresentation Ω q}
  {hd : 2 ≤ n+1} {ell ε e : ℝ} {seams : Set (E (n+1))}

namespace Table
variable (L : Table I seams q hd B ell) (hd3 : 3 ≤ n+1) (he : 0 < e) (hB : Ω ≤ B)

set_option maxHeartbeats 2400000 in
theorem select_normal_row (hq : 1 ≤ q) (J : P.MixedJoins q) (hs : seams = J.selected) (hb : Bornology.IsBounded (B : Set (E (n+1)))) (r : ℕ) {Λ ν : ℝ} (hΛ : 0 < Λ)
    (hl : Λ ≤ demand (Nat.unpair r).2) (hn : slope (Nat.unpair r).2 ≤ ν) :
    let s := (Nat.unpair r).1
    ∃ Z : Chosen I seams q (s+1) hd hB (L.datum hd3 he).u
      (L.C s) (L.G s) (L.H s) ell Λ ν, Z.r = r ∧ Z.t = (Nat.unpair r).2 ∧ HEq Z.row (L.row r) ∧
      FitV8.FullLimits Z.motion Z.lifted ∧ Nonempty (SharpPolynomialRates Z.motion (L.G s)) ∧
      ∀ j, FitV8.TargetNormals J Z.motion (L.G s) j := by
  let D := L.row r
  let U := L.datum hd3 he
  have hu : tsupport U.value ⊆ (L.C (Nat.unpair r).1).support :=
    (L.datum_support hd3 he).trans (L.support _).symm.subset
  obtain ⟨K,hK⟩ := L.signal_tail hd3 he hB r
  obtain ⟨M,hM⟩ := eventually_atTop.mp (FitV8.nearest_component hq J D.motion (D.selected.trans hs) D.sharp)
  obtain ⟨m,hg,hm,hmm⟩ := ((thin_grade_eventually D.motion hΛ hl (slope_gt_one _) hn).and
    ((eventually_ge_atTop K).and (eventually_ge_atTop M))).exists
  refine ⟨⟨r,(Nat.unpair r).2,D,hl,hn,m,hg,hK m hm,transported_common hB U hu D.motion D.sharp⟩,rfl,rfl,HEq.rfl,
    FitV8.limits _ hb _,⟨thinRates D.sharp hg⟩,?_⟩
  intro j
  exact hM (2*j+m) (by omega)

end Table
end RitzPk.Completion.Public.PolynomialHistory.Twin

namespace RitzPk.FitV8
open RitzMain.Analysis.Sobolev Completion Completion.Public
open Completion.Public.PolynomialHistory Set Presentation Presentation.Refinement
variable {n q N : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

theorem boundary_only (hd : 2 ≤ n+1) (hq : 1 ≤ q) (B : Data Ω q N)
    (h : B.HolderBelowOne) (J : Incident B) :
    ∃ (P : BoundaryPresentation Ω q) (R : Refinement B P),
      (∀ σ ∈ B.facets,
        (face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), (R.part i).label '' refFace P i) ∧
        (B.β '' face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), physFace P i)) ∧
      P.HolderBelowOne ∧ ∃ H : P.MixedJoins q, H.selected = B.β '' carrier J.pieces ∧
        MixedMotion hd P H ∧ (∀ hd3 : 3 ≤ n+1, Twin.PinnedHistory P H hd3) := by
  obtain ⟨P,⟨R⟩,hP,H,he⟩ := realize_incident hd hq B h J
  exact ⟨P,R,fun σ hσ => ⟨R.cover_parameter (by omega) _ hσ,
    R.cover_physical (by omega) _ hσ⟩,hP,H,he,mixedMotion hd hq P hP H B.nonempty,
    fun hd3 => I05_pinned_history hd3 hq P hP H B.nonempty⟩

end RitzPk.FitV8
