import RitzPk.Completion.Public.SuppliedLocalizedBank
import RitzPk.Completion.Geometry.SuppliedChildBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedLocalized
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open Geometry
open scoped Classical Topology Distributions ENNReal

variable {d q k : ℕ} {Ω O : TopologicalSpace.Opens (E d)}

structure NormalizedInsertion (B : SuppliedMappedFamily Ω)
    (P : ControlledPolynomialSupply O B q) (H : HostSelection O B)
    (k : ℕ) (hd : 2≤ d) (C : SuppliedNormalized.InsertionConstants)
    (Lnew factor : ℝ) (m n : ℕ) where
  replacement : OneHostReplacement (B.mesh m)
  host_eq : replacement.host=H.host m
  certificate : SignedStageCertificate (replacement.mesh.pkStage k) H.compact
    (C.signal*C.gamma^n) C.reaction
  positive : ∀x,0≤ certificate.input x
  shape : replacement.mesh.ShapeBound C.shape
  minimum : min (B.mesh m).minDiameter
    (C.alpha*hostSize B H m*C.rho^n)≤ replacement.mesh.minDiameter
  energy : ‖H01_gradient (B.domain m) (H01_test (B.domain m) certificate.input)‖^2≤
    (hostSize B H m)^(d-2)*(C.energy*C.normBase^n)^2
  polynomial : replacement.mesh.PolynomialGeometryOn q
  metric : replacement.mesh.MetricBounds Lnew
  regular : ∀i,RegularCellExtension (replacement.mesh.T i) 2
  secondDerivative : ∀i x,x∈(replacement.mesh.T i).refCell →
    ‖iteratedFDeriv ℝ 2 (replacement.mesh.T i).forward x‖≤
      factor*P.secondConstant*(diam (replacement.mesh.T i).cell)^2
  forwardDerivative : ∀j : ℕ,2≤ j → j≤ q → ∀i x,x∈(replacement.mesh.T i).refCell →
    ‖iteratedFDeriv ℝ j (replacement.mesh.T i).forward x‖≤
      factor*P.forwardConstant j*(diam (replacement.mesh.T i).cell)^j

/-- This is a produced all-depth family, not a new original premise.
Only the already constructed localized bank and fixed supplied bounds
enter the choice of the normalization constants. -/
theorem normalized_insertions_exists
    (hd : 2≤ d) (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (H : HostSelection O B) (bank : InsertionBank B P H k hd) :
    ∃ Lnew factor : ℝ,0<Lnew ∧ 1≤ factor ∧
      ∀m,bank.onset≤ m → ∀n,
        Nonempty (NormalizedInsertion B P H k hd bank.constants Lnew factor m n) := by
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
    forwardDerivative := ?_ }⟩
  intro j hj hjq
  exact hmetric.2 j (hjq.trans (le_max_left _ _)) (P.forwardConstant j)
    (P.forwardConstant_nonneg j) (P.forwardDerivative j hj hjq m)

end RitzPk.Completion.Public.SuppliedLocalized
