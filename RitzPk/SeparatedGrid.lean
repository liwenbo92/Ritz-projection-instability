import RitzPk.LocalizedSeries
import RitzPk.Completion.Public.PersistentSeedMetrics
import RitzPk.Completion.Geometry.PersistentFrozenLocalization

/-!
# Physical separation for the equal-clock graded grid

The top cells cover the closure of the entire placed seed. Each of
these closed cells lies in the *open* sibling reserved for that level.
In particular the argument includes every collar of the dual.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}
  {H : PersistentHistoryConstants (n+1) k}

open PersistentFrozen GridLedger

def seedBody (A : Calibration H B) (q : ℕ) (c : E (n+1)) :=
  physicalSectionScale c (dyadic q * A.η) '' closure (H.seed.geometry.outer : Set (E (n+1)))

theorem seedBody_compact (A : Calibration H B) (q : ℕ) (c : E (n+1)) :
    IsCompact (seedBody A q c) := by
  apply (H.catalogue.input 0).bounded.isCompact_closure.image
  change Continuous (fun x : E (n+1) => c + (dyadic q * A.η) • x)
  fun_prop

theorem RetainedPatch.closed_subset {A : Calibration H B} {j q : ℕ}
    {U : MappedMesh Ω} (X : RetainedPatch A j q U U (Equiv.refl _))
    {W : Set (E (n+1))} (h : ∀ t ∈ range X.embed, (U.T t).cell ⊆ W) :
    seedBody A q X.center ⊆ W := by
  intro x hx
  have hc : x ∈ closure (affinePlacedOpen X.center (A.scale_pos q) H.seed.geometry.outer :
      Set (E (n+1))) := by
    have he := (similarityHomeomorph (LinearIsometryEquiv.refl ℝ (E (n+1)))
      X.center (A.scale_pos q).ne').image_closure (H.seed.geometry.outer : Set (E (n+1)))
    exact he.subset hx
  obtain ⟨s,hs⟩ := (A.placed j q X.center).exists_top_cell_of_closure hc
  apply h (X.embed s) (mem_range_self s)
  rw [X.sourceCell]
  exact hs

namespace SeedGrid
variable {D : Bank I K}

def Budget.separatedHosts (U : Budget D) (hi : I.support ⊆ (B : Set (E (n+1))))
    (P : Parameters) (r : ℕ → ℕ) (hm : StrictMono r) (hs : 1 ≤ r 0) :
    SeparatedHosts Ω I.support (fun j =>
      seedBody (U.rates.bounds.calibration I hi P) (r j)
        ((U.run hi P r hm hs).patch j).center) := by
  let Y := U.stream hi P r hm hs
  have sub (j : ℕ) := (Y j).patch.closed_subset (Y j).core
  refine ⟨fun j => seedBody_compact _ _ _,fun j => (Y j).patch.body,?_,
    accumulation I,accumulation_inside,?_,?_⟩
  · intro i j hij
    exact (anchorOpen_disjoint (I := I) (by omega : 0 < n+1)
      (Y i).positive (Y j).positive (hm.injective.ne hij)).mono (sub i) (sub j)
  · intro j hx
    exact accumulation_not_anchor (by omega : 0 < n+1) _ (Y j).positive (sub j hx)
  · intro x hx
    obtain ⟨V,hV,hx',hf⟩ :=
      anchors_locallyFiniteOff (I := I) r (fun j => (Y j).positive) hm.injective x hx
    refine ⟨V,hV,hx',hf.subset ?_⟩
    rintro j ⟨y,hy,hj⟩
    exact ⟨y,hy,sub j hj⟩

theorem separated_estimates (I : Grid.InitialReservoir R)
    (ha : R.mesh.WholeMapAffine (I.subdivision.parent I.cell))
    (hi : I.support ⊆ (B : Set (E (n+1)))) (K : S.CanonicalInputs hk) :
    ∃ (G : Bounds K) (κ lo up : ℝ), 0 < κ ∧ 0 < lo ∧ 0 < up ∧
      ∀ (P : Parameters) (r : ℕ → ℕ), StrictMono r → 1 ≤ r 0 →
        ∃ X : ReferenceRun R (G.calibration I hi P) r r,
          Nonempty (SeparatedHosts Ω I.support (fun j =>
            seedBody (G.calibration I hi P) (r j) (X.patch j).center)) ∧
          ∀ j, NodalImage.RefShape (X.raw j).mesh κ ∧
          (lo * dyadic (r j) ≤ (X.raw j).mesh.maxDiameter ∧
            (X.raw j).mesh.maxDiameter ≤ up * dyadic (r j)) ∧
          ∀ t, (((X.raw j).mesh.T t).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty →
            lo * dyadic (r j) ≤ diam ((X.raw j).mesh.T t).cell := by
  obtain ⟨D⟩ := bank_exists I ha K
  obtain ⟨U⟩ := budget_exists D
  obtain ⟨κ,hκ,hshape⟩ := uniform_shapes U
  refine ⟨U.rates.bounds,κ,U.rates.creation,U.upper,hκ,U.rates.creation_pos,U.upper_pos,?_⟩
  intro P r hm hs
  refine ⟨U.run hi P r hm hs,⟨U.separatedHosts hi P r hm hs⟩,?_⟩
  intro j
  let Y := (U.stream hi P r hm hs j).toState
  exact ⟨hshape Y,⟨U.max_lower hi P r hm hs j,U.max_upper Y⟩,U.frontier_floor hi P r hm hs j⟩

end SeedGrid
end RitzPk.Completion.Public.PolynomialHistory
