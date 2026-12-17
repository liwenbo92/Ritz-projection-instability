import RitzPk.Completion.Public.BandSeries
import RitzPk.Completion.Public.SuppliedNormalizedChildren

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.SuppliedLocalized
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open Geometry
open RitzPk.Completion.Inputs
open scoped Classical Topology Distributions ENNReal

variable {d q k : ℕ} {Ω O : TopologicalSpace.Opens (E d)}

/-- The shape and derivative constants are selected once per original
bank, before any stage, retained depth, or grading parameters. -/
theorem normalized_insertions_preserve_certificate
    (hd : 2 ≤ d) (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (H : HostSelection O B) (bank : InsertionBank B P H k hd) :
    ∃ Lnew factor : ℝ, 0 < Lnew ∧ 1 ≤ factor ∧
      ∀ m (hm : bank.onset ≤ m) n,
        ∃ Y : NormalizedInsertion B P H k hd bank.constants Lnew factor m n,
          Y.certificate.input = (bank.insert m hm n).certificate.input ∧
          (Y.certificate.dual.val : H01 (B.domain m)) =
            ((bank.insert m hm n).certificate.dual.val : H01 (B.domain m)) := by
  obtain ⟨Lnew,factor,hLnew,hfactor,hnorm⟩ :=
    FixedHostNormalized.exists_uniform_normalization (by omega : 0<d)
      P.L bank.referenceShape P.L_pos bank.referenceShape_pos q
  refine ⟨Lnew,factor,hLnew,hfactor,?_⟩
  intro m hm n
  let Z := bank.insert m hm n
  let R := realization B P m
  let N := Z.referenceFilling
  let replacement := FixedHostNormalized.replacement R (H.host m) N hd Z.wholeBoundary
  have hraw : Z.replacement.mesh=FixedHost.mesh R (H.host m) N :=
    congrArg OneHostReplacement.mesh Z.replacement_eq
  have hspace : (replacement.mesh.pkStage k).V=(Z.replacement.mesh.pkStage k).V :=
    (FixedHostNormalized.fullSpace_eq R (H.host m) N k).trans
      (congrArg (fun M : MappedMesh (B.domain m) => (show Submodule ℝ (H01 (B.domain m)) from (M.pkStage k).V)) hraw).symm
  let certificate : SignedStageCertificate (replacement.mesh.pkStage k) H.compact
      (bank.constants.signal*bank.constants.gamma^n) bank.constants.reaction := {
    input := Z.certificate.input
    support := Z.certificate.support
    unit := Z.certificate.unit
    dual := ⟨Z.certificate.dual.val,hspace.symm ▸ Z.certificate.dual.property⟩
    signal_bound := Z.certificate.signal_bound
    allProbe := fun v=>Z.certificate.allProbe ⟨v.val,hspace ▸ v.property⟩ }
  have hmetric := hnorm (B.domain m) R (H.host m) N (P.normalized m) Z.referenceShape
  have hshape : replacement.mesh.ShapeBound bank.constants.shape := by
    exact FixedHostNormalized.shape R (H.host m) N (by simpa only [hraw] using Z.shape)
  have hminimum : min (B.mesh m).minDiameter
      (bank.constants.alpha*hostSize B H m*bank.constants.rho^n)≤replacement.mesh.minDiameter := by
    have hb := Z.minimum
    rw [hraw,← (FixedHostNormalized.extrema R (H.host m) N).1] at hb
    exact hb
  let Y : NormalizedInsertion B P H k hd bank.constants Lnew factor m n := {
    replacement := replacement
    host_eq := rfl
    certificate := certificate
    positive := Z.positive
    shape := hshape
    minimum := hminimum
    energy := Z.energy
    polynomial := replacement.preserves_polynomial_geometry q (P.polynomial m)
    metric := hmetric.1
    regular := FixedHostNormalized.regular R (H.host m) N (P.regular m)
    secondDerivative := hmetric.2 2 (le_max_right _ _) P.secondConstant
      P.secondConstant_nonneg (P.secondDerivative m)
    forwardDerivative := fun j hj hjq =>
      hmetric.2 j (hjq.trans (le_max_left _ _)) (P.forwardConstant j)
        (P.forwardConstant_nonneg j) (P.forwardDerivative j hj hjq m) }
  exact ⟨Y,rfl,rfl⟩

namespace BandBanks
variable {hd : 2 ≤ d} (F : BandBanks O hd) (ε : ℝ) (hε : 0 < ε)

/-- This proposition only fixes the two physical objects of an already
selected entry. The normalized certificate supplies its own membership
and all-probe bound. -/
def MatchesEntry (i : ℕ) {Lnew factor : ℝ}
    (Y : NormalizedInsertion (F.B (bandLabel i)) (F.P (bandLabel i))
      (F.H (bandLabel i)).toHostSelection (bandDegree i) hd
      (F.bank (catalogueDegreeIndex i)).constants Lnew factor
      (F.stageIndex ε hε i) (catalogueDepthIndex i + 1)) : Prop :=
  Y.certificate.input = (F.active ε hε i).certificate.input ∧
  (Y.certificate.dual.val : H01 ((F.B (bandLabel i)).domain (F.stageIndex ε hε i))) =
    ((F.active ε hε i).certificate.dual.val :
      H01 ((F.B (bandLabel i)).domain (F.stageIndex ε hε i)))

section Entry
variable (i : ℕ) {Lnew factor : ℝ}
  (Y : NormalizedInsertion (F.B (bandLabel i)) (F.P (bandLabel i))
    (F.H (bandLabel i)).toHostSelection (bandDegree i) hd
    (F.bank (catalogueDegreeIndex i)).constants Lnew factor
    (F.stageIndex ε hε i) (catalogueDepthIndex i + 1))
  (he : F.MatchesEntry ε hε i Y)

/-- Preserve locality on the same physical host, by the literal source
and dual equalities supplied by the normalization producer. -/
def normalizedWitness :
    Geometry.SuppliedNormalized.PlacedLocality Y.certificate (F.host ε hε i) :=
  (F.witness ε hε i).repack Y.certificate he.1 he.2

theorem normalized_profile_eq :
    (F.normalizedWitness ε hε i Y he).profile = (F.sources ε hε).profile i := rfl

theorem normalized_localDual_eq :
    (F.normalizedWitness ε hε i Y he).localDual = (F.witness ε hε i).localDual := rfl

def normalizedOutput (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) : ℝ≥0∞ :=
  physicalEssentialSup (F.ambient (bandLabel i))
    ((Y.replacement.mesh.pkStage (bandDegree i)).ambientRitz
      (F.ambient (bandLabel i)) ((F.B (bandLabel i)).inside (F.stageIndex ε hε i)) hd
      (H01_inclusion (F.P (bandLabel i)).originalInside (F.commonInput ε hε hd3 hsmall).u))

include he in
/-- Every such normalized replacement tests the exact same original
series. The catalogue is not reconstructed after normalization. -/
theorem normalized_selected_growth (hd3 : 3 ≤ d) (hsmall : ε ≤ 1) :
    let C := (F.bank (catalogueDegreeIndex i)).constants
    F.normalizedOutput ε hε i Y hd3 hsmall ≠ ⊤ ∧
    (F.coefficient ε hε i * (C.signal*C.gamma^(catalogueDepthIndex i+1)))/C.reaction ≤
      (F.normalizedOutput ε hε i Y hd3 hsmall).toReal := by
  exact Geometry.SuppliedNormalized.PlacedLocality.selected_growth_of_budget
    (G := F.sources ε hε) (j := i) (L := F.normalizedWitness ε hε i Y he)
    (hprofile := F.normalized_profile_eq ε hε i Y he)
    (hO := (F.P (bandLabel i)).originalInside)
    (hD := (F.B (bandLabel i)).inside (F.stageIndex ε hε i))
    hd (F.bank (catalogueDegreeIndex i)).constants.reaction_pos
    (F.coefficient ε hε)
    (fun l => catalogueNormBudget ε (retainedAddress (F.cut ε hε) l))
    (levelCoefficient_range _ (retainedLevel_positive (F.cut ε hε)))
    (enumeratedCatalogueBudget_summable ε _ (retainedAddress_injective (F.cut ε hε)))
    (F.source_budget ε hε hd3 hsmall)

end Entry

/-- One uniform normalization choice for each degree-label pair,
simultaneously covering all its selected entries with the same constants.
The address equality is applied before selecting the insertion. -/
theorem normalized_band_entries :
    ∃ Lnew factor : ℕ → ℝ, (∀ s, 0 < Lnew s) ∧ (∀ s, 1 ≤ factor s) ∧
      ∀ i : ℕ, ∃ Y : NormalizedInsertion (F.B (bandLabel i)) (F.P (bandLabel i))
        (F.H (bandLabel i)).toHostSelection (bandDegree i) hd
        (F.bank (catalogueDegreeIndex i)).constants (Lnew (catalogueDegreeIndex i))
        (factor (catalogueDegreeIndex i)) (F.stageIndex ε hε i) (catalogueDepthIndex i + 1),
          F.MatchesEntry ε hε i Y := by
  have h (s : ℕ) := normalized_insertions_preserve_certificate hd
    (F.B (Nat.unpair s).2) (F.P (Nat.unpair s).2)
    (F.H (Nat.unpair s).2).toHostSelection (F.bank s)
  choose Lnew factor hL hf hY using h
  refine ⟨Lnew,factor,hL,hf,?_⟩
  intro i
  exact hY (catalogueDegreeIndex i) (F.stageIndex ε hε i) (F.ready ε hε i)
    (catalogueDepthIndex i + 1)

end BandBanks
end RitzPk.Completion.Public.SuppliedLocalized
