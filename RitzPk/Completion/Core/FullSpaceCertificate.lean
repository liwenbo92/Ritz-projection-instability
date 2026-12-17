import RitzPk.Completion.Core.SignedCertificates
import RitzPk.Geometry.MappedMeshes

/-! Reindex a signed certificate along equality of full physical spaces.
The dual stays in the same ambient Sobolev space. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.SignedStageCertificate
open RitzMain.Analysis.Sobolev Set
variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)}

def transferCertificate {M M' : MappedMesh D} {K : Set (E d)} {s C : ℝ}
    (h : (M'.pkStage k).V = (M.pkStage k).V)
    (Z : SignedStageCertificate (M.pkStage k) K s C) :
    SignedStageCertificate (M'.pkStage k) K s C where
  input := Z.input
  support := Z.support
  unit := Z.unit
  dual := ⟨Z.dual.val, h.ge Z.dual.property⟩
  signal_bound := Z.signal_bound
  allProbe := fun v => Z.allProbe ⟨v.val, h.le v.property⟩

theorem transferCertificate_input {M M' : MappedMesh D} {K : Set (E d)} {s C : ℝ}
    (h : (M'.pkStage k).V = (M.pkStage k).V)
    (Z : SignedStageCertificate (M.pkStage k) K s C) :
    (transferCertificate h Z).input = Z.input := rfl

end RitzPk.Completion.SignedStageCertificate
