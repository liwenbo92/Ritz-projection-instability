import V09Audit.Supplied
import V09Audit.Atlas
import V09Audit.Transfer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace RitzPk.FitV8.Weak.History
open RitzMain.Analysis.Sobolev RitzMain.Geometry Completion Completion.Public Completion.Geometry
open Completion.Public.PolynomialHistory Set
variable {n q : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

open V09Audit
open scoped Classical

def PaperWindows (ω : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ a : ℝ, 1 < a ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    ∃ r : ℕ, m ≤ r ∧ (r : ℝ) ≤ a*m ∧ favorableLevel ω ε r

def PaperDensity (ω : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
    c*m ≤ ((Finset.Icc 1 m).filter (fun r => favorableLevel ω ε r)).card

theorem extend_windows {ω : ℝ → ℝ} (hw : PaperWindows ω) : FavorablePowerWindows ω := by
  intro ε hε
  obtain ⟨a,ha,N,h⟩ := hw (min ε (1/2)) (by positivity)
    ((min_le_right _ _).trans_lt (by norm_num))
  refine ⟨a,ha,N,?_⟩
  intro m hm
  obtain ⟨r,h1,h2,h3⟩ := h m hm
  exact ⟨r,h1,h2,favorableLevel_mono_exponent (min_le_left _ _) h3⟩

theorem paper_iff {ω : ℝ → ℝ} (hm : MonotoneOn ω (Ici 0)) :
    PaperDensity ω ↔ PaperWindows ω := by
  constructor
  · intro h
    have hd : FavorableLowerDensity ω := by
      intro ε hε
      obtain ⟨c,hc,N,hN⟩ := h (min ε (1/2)) (by positivity)
        ((min_le_right _ _).trans_lt (by norm_num))
      refine ⟨c,hc,N,?_⟩
      intro m hn
      apply (hN m hn).trans
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro r hr
      obtain ⟨hr,hf⟩ := Finset.mem_filter.mp hr
      exact Finset.mem_filter.mpr ⟨hr,favorableLevel_mono_exponent (min_le_left _ _) hf⟩
    exact fun ε hε _ => hd.powerWindows ε hε
  · exact fun h ε hε _ => (extend_windows h).lowerDensity hm ε hε

theorem graph_windows (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (hb : Bornology.IsBounded (Ω : Set (E (n+1))))
    (hne : (Ω : Set (E (n+1))).Nonempty)
    (hr : HasOneSidedRegularBoundary (Ω : Set (E (n+1))) q) :
    Nonempty (Atlas Ω q) ∧
    ∃ (P : BoundaryPresentation Ω q) (J : P.MixedJoins q) (T : ReconstructedBoundaryReference P),
      J.selected = ∅ ∧ T.realization = P.realization.toRegularRealization.toFixedRealization ∧
      (∀ L : Atlas Ω q, Controlled T.realization q L.gauge) ∧
      ((∃ L : Atlas Ω q, PaperWindows L.gauge.ω) ∨
        PaperWindows (fullVolumeModulus T.realization q) →
      ∃ (B : TopologicalSpace.Opens (E (n+1))), Ω ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
      ∃ K : Set (E (n+1)), IsCompact K ∧ K ⊆ interior T.core ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
        (H : PersistentHistoryConstants (n+1) k) (b M : ℝ), 0 < M ∧ C.support = K ∧
        ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν → Result J T C G H hd b M ell Λ ν) := by
  refine ⟨atlas_exists hb hr,?_⟩
  obtain ⟨A⟩ := P18.roughGauge_exists (by omega : 0 < n+1) hb hne
    (P18.regular_lipschitz (Ω := Ω) hq hr)
  obtain ⟨B⟩ := A.level_exists
  obtain ⟨R,hhost,hvol,hcharts⟩ := B.exact_initialization (by omega) hq hb hne hr
  let U : BoundaryRegularRealization Ω 1 :=
    { toRegularRealization := R.toRegularRealization
      referenceDomain := R.referenceDomain
      referenceMesh := R.referenceMesh
      referenceCells := R.referenceCells
      sameReferenceCells := R.sameReferenceCells
      gluedMap := R.gluedMap
      gluedOnCell := R.gluedOnCell
      interiorImage := R.interiorImage
      regularOpen := R.regularOpen
      boundaryRegular := fun i s h =>
        { map := (R.boundaryRegular i s h).map
          neighborhood := (R.boundaryRegular i s h).neighborhood
          neighborhood_open := (R.boundaryRegular i s h).neighborhood_open
          contains := (R.boundaryRegular i s h).contains
          regular := (R.boundaryRegular i s h).regular.of_le (by exact_mod_cast hq)
          agrees := (R.boundaryRegular i s h).agrees } }
  let reg : ∀ i, RegularCellExtension (U.mesh.T i) q := fun i => (hvol i).some
  have ctrl : ∀ L : Atlas Ω q, Controlled U.toRegularRealization.toFixedRealization q L.gauge := by
    intro L
    apply controlled
    intro i x
    change Jet q L.gauge (R.mesh.T i).forward x
    obtain ⟨a,ha⟩ := hcharts i
    rw [ha]
    exact B.extension_bound hq (L.bound hq) a x
  obtain ⟨P,hP,J,hJ⟩ := P18.local_presentation hd hq U hne hr reg
  have host : ∃ i, P.realization.mesh.WholeMapAffine i := by
    rw [hP]
    exact hhost
  obtain ⟨i,hf⟩ := host
  obtain ⟨I⟩ := reservoir_of_whole_cell P.realization.toRegularRealization.toFixedRealization i hf
  let T := unchangedVolume P I
  have hc : ∀ L : Atlas Ω q, Controlled T.realization q L.gauge := by
    change ∀ L : Atlas Ω q, Controlled P.realization.toRegularRealization.toFixedRealization q L.gauge
    rwa [hP]
  refine ⟨P,J,T,hJ,rfl,hc,?_⟩
  intro good
  have ht : ∀ j, RegularCellExtension (T.realization.mesh.T j) q := by
    change ∀ j, RegularCellExtension (P.realization.mesh.T j) q
    rwa [hP]
  apply volume_windows hd hq J T ht
  rcases good with ⟨L,hL⟩|h
  · exact (hc L).windows (extend_windows hL)
  · exact extend_windows h

end RitzPk.FitV8.Weak.History
end
