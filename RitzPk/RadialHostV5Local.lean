import RitzPk.DomainV5Common
import RitzPk.DomainV5Data
import RitzPk.DomainV5Position
import RitzPk.MovingFixed
import RitzPk.LocalDefect
import RitzPk.RawSupplyOnReference

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedLocalized
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open Geometry
open scoped Classical Topology Distributions ENNReal

variable {d q k : ℕ} {Ω O : TopologicalSpace.Opens (E d)}

set_option maxHeartbeats 1200000 in
theorem local_insertions
    (hd : 2≤ d) (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (H : HostSelection O B) (bank : InsertionBank B P H k hd) :
    ∃ Lnew factor : ℝ,0<Lnew ∧ 1≤ factor ∧
      ∀ m (hm : bank.onset ≤ m) n,
        ∃ Y : NormalizedInsertion B P H k hd bank.constants Lnew factor m n,
          Y.certificate.input = (bank.insert m hm n).certificate.input ∧
          Y.certificate.dual.val = (bank.insert m hm n).certificate.dual.val := by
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
      (bank.constants.alpha*hostSize B H m*bank.constants.rho^n)≤ replacement.mesh.minDiameter := by
    have hb := Z.minimum
    rw [hraw,← (FixedHostNormalized.extrema R (H.host m) N).1] at hb
    exact hb
  refine ⟨{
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
    forwardDerivative := ?_ },rfl,rfl⟩
  intro j hj hjq
  exact hmetric.2 j (hjq.trans (le_max_left _ _)) (P.forwardConstant j)
    (P.forwardConstant_nonneg j) (P.forwardDerivative j hj hjq m)

end RitzPk.Completion.Public.SuppliedLocalized
