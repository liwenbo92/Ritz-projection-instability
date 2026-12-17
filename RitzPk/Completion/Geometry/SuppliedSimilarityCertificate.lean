import RitzPk.Completion.Geometry.TrialFreeRepresentation
import RitzPk.Completion.Geometry.SuppliedSimilarityMembership
import RitzPk.Completion.Core.SignedCertificates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace RitzPk.Completion.SuppliedSimilarity
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped Classical ENNReal Distributions

variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

section Placement
variable (hd : 2≤d) (c : E d) {r : ℝ} (hr : 0<r)
  (himage : imageOpen c hr D≤Ω) (M : MappedMesh D) (N : MappedMesh Ω)
  (parent : Fin M.n → Fin N.n) (A : Fin M.n → E d≃ᵃ[ℝ]E d)
  (hA : ∀ j, BijOn (A j) (M.T j).refCell (N.T (parent j)).refCell)
  (hmap : ∀ j ξ, ξ∈(M.T j).refCell →
    (N.T (parent j)).forward (A j ξ)=map c r ((M.T j).forward ξ))
  (hexterior : ∀ i, (∃ j,parent j=i) ∨ Disjoint (N.T i).cell (imageOpen c hr D:Set (E d)))
  (k : ℕ) {K : Set (E d)} {s C : ℝ} (hC : 0≤C)
  (P : SignedStageCertificate (M.pkStage k) K s C)
  (hreact : ∀ v : FreeMappedProbe M (fun _=>k), freeMappedSup v≠⊤ →
    |freeMappedPair v P.dual.val|≤C*(freeMappedSup v).toReal)

def placedCertificate : SignedStageCertificate (N.pkStage k) (map c r '' K) s C where
  input := affineExtendTest himage (test c hr D P.input)
  support := by
    intro x hx
    have hs := similarityTransport_tsupport_subset (LinearIsometryEquiv.refl ℝ (E d))
      c hr.ne' P.input.hasCompactSupport hx
    obtain ⟨y,hy,rfl⟩ := hs
    exact ⟨y,P.support hy,rfl⟩
  unit := (affineExtendTest_eLpNorm himage _ ∞).trans
    (affineSimilarityTest_unit (LinearIsometryEquiv.refl ℝ (E d)) c hr.ne' P.input P.unit)
  dual := ⟨place c hr himage P.dual.val,
    placed_dual_mem c hr himage M N parent A hA hmap hexterior k P.dual⟩
  signal_bound := by
    rw [affineExtendTest_H01]
    change s≤|H01_dirichlet (imageOpen c hr D) (H01_test _ (test c hr D P.input))
      (compensated c hr D P.dual.val)|
    rw [compensated_test_pairing hd]
    exact P.signal_bound
  allProbe := by
    obtain ⟨free⟩ := Geometry.mappedTrial_freeRepresentation N k
    intro v
    have hfinite : freeMappedSup (free.probe v)≠⊤ := by
      rw [free.sup_eq]
      exact (N.pkStage k).supFinite v
    have hb := place_freeReaction c hr himage M N parent
      (fun j => (A j).toAffineMap) (fun j => (hA j).1) hmap k hd
      P.dual.val hC hreact (free.probe v) hfinite
    rw [free.pair_eq,free.sup_eq] at hb
    exact hb

theorem placedCertificate_source_energy :
    ‖H01_gradient Ω (H01_test Ω
      (placedCertificate hd c hr himage M N parent A hA hmap hexterior k hC P hreact).input)‖^2=
      r^(d-2)*‖H01_gradient D (H01_test D P.input)‖^2 := by
  change ‖H01_gradient Ω (H01_test Ω (affineExtendTest himage (test c hr D P.input)))‖^2=_
  rw [affineExtendTest_gradient]
  exact similarityTestFunction_gradient_norm_sq hd (LinearIsometryEquiv.refl ℝ (E d)) c hr D P.input

theorem placedCertificate_freeReaction :
    ∀ v : FreeMappedProbe N (fun _=>k), freeMappedSup v≠⊤ →
      |freeMappedPair v
        ((placedCertificate hd c hr himage M N parent A hA hmap hexterior k hC P hreact).dual.val)|≤
          C*(freeMappedSup v).toReal :=
  place_freeReaction c hr himage M N parent (fun j => (A j).toAffineMap)
    (fun j => (hA j).1) hmap k hd P.dual.val hC hreact

end Placement

end RitzPk.Completion.SuppliedSimilarity
