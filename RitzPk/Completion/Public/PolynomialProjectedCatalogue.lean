import RitzPk.Completion.Public.PolynomialReconstruction
import RitzPk.Completion.Public.CommonInputAdmission
import RitzPk.Completion.Inputs.FixedRealizationCatalogueProducer
import RitzPk.Completion.Public.PolynomialCoreReservoir
import RitzPk.Completion.Core.UniversalReferenceClock

/-! Common preparation for a fixed presentation and all solution degrees.
Keep the fixed-family result separate from the missing moving-row proof. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzPk.Completion.Inputs Set MeasureTheory Filter
open Geometry.PersistentReference PolynomialHistory
open scoped Classical ENNReal Distributions Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure ProjectedCatalogue (hd : 2 ≤ d) (P : BoundaryPresentation Ω q) where
  T : ReconstructedBoundaryReference P
  regular : ∀ i, RegularCellExtension (T.realization.mesh.T i) q
  transfer : JetTransfer P T.realization
  I : Grid.InitialReservoir T.realization
  inside : I.support ⊆ T.core
  affine : T.realization.mesh.WholeMapAffine (I.subdivision.parent I.cell)
  banks : DegreeBanks I hd

theorem projected_catalogue (hd : 2 ≤ d) (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (hne : (Ω : Set (E d)).Nonempty) : Nonempty (ProjectedCatalogue hd P) := by
  obtain ⟨T,reg,⟨tr⟩⟩ := projected_reconstruction hd hq P hne
  obtain ⟨I,hi,ha⟩ := SeedGrid.core_reservoir (by omega) T
  obtain ⟨G⟩ := degreeBanks_exists hd I
  exact ⟨⟨T,fun i => Classical.choice (reg i),tr,I,hi,ha,G⟩⟩

namespace ProjectedCatalogue
variable {hd : 2 ≤ d} {P : BoundaryPresentation Ω q} (Y : ProjectedCatalogue hd P)

def coreModel : RegularAffineCoreRealization Ω q where
  toAffineCoreRealization := ⟨Y.T.realization,Y.T.core,Y.T.coreCompact,Y.T.coreInterior,
    Y.T.coreInside,Y.T.coreAffine⟩
  regular := Y.regular

theorem subpower (hP : P.HolderBelowOne) :
    SubpowerModulus (fullVolumeModulus Y.T.realization q) :=
  fullVolumeModulus_subpower Y.T.realization Y.regular
    (fun α ha ha' => Y.transfer.holder ha ha'.le (hP α ha ha'))

/-- One actual input, with the small energy needed for moving rows.
On the fixed reference we get the exact bank rates and support. The
choice of ell is also postponed until after the input is fixed. -/
theorem fixed_input (hd3 : 3 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : CommonInput Ω ε,
      ‖H01_gradient Ω U.u‖ < ε ∧ ‖H01_gradient Ω U.u‖^2 ≤ (min 1 ε)^2/9 ∧
      tsupport U.value ⊆ Y.I.support ∧
      U.u = (Y.banks.commonInput hd3 (min 1 ε) (min 1 ε / 3)
        (lt_min zero_lt_one hε) (min_le_left _ _)
        (div_nonneg (lt_min zero_lt_one hε).le (by norm_num)) le_rfl).u ∧
      ∀ ell : ℝ, 0 < ell → ∀ s : ℕ, ∃ C : StructuralConstants d Ω,
        C.support = Y.I.support ∧
        C.signal = (Y.banks.bank s).frozen.signal / (Y.banks.bank s).frozen.reaction ∧
        C.growth = (Y.banks.bank s).frozen.gamma ∧
        ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
          ∃ F : StrongFamily Ω (s+1) hd .nonnegative C ell Λ ν,
            FixedInputGrowth F U.u ∧
            Nonempty (FixedFamilyExtras Y.T.realization (s+1) hd C ell Λ ν F) := by
  let e := min 1 ε
  have he : 0 < e := lt_min zero_lt_one hε
  have he1 : e ≤ 1 := min_le_left _ _
  have ht : 0 < e / 3 := by positivity
  let V := Y.banks.commonInput hd3 e (e/3) he he1 ht.le le_rfl
  have hv : ‖H01_gradient Ω V.u‖ < ε := by
    linarith [V.energy, show e ≤ ε from min_le_right _ _]
  have hs : ‖H01_gradient Ω V.u‖^2 ≤ e^2 / 9 := by
    have hh := pow_le_pow_left₀ (norm_nonneg (H01_gradient Ω V.u)) V.energy 2
    linarith
  let U : CommonInput Ω ε := { V with energy := hv.le }
  refine ⟨U,hv,hs,Y.banks.commonInput_support hd3 e (e/3) he he1 ht.le le_rfl,rfl,?_⟩
  intro ell hell s
  exact Y.banks.fixed_family_at hd3 ell e (e/3) hell he he1 ht le_rfl s

end ProjectedCatalogue
end RitzPk.Completion.Public
