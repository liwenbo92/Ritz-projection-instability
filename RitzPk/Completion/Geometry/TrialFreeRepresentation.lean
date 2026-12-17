import RitzPk.Geometry.HostCompletion
import RitzPk.Theorems.MappedEndpoints
import RitzMain.Analysis.H01DomainNorms
import RitzMain.Analysis.LpZeroExtension

/-! A full H01 trial has a free representative. This interface does not
require adaptive transport, positive padding or any H10 construction. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped ENNReal Distributions BigOperators
variable {d : ℕ}

/-- Actual restriction of a global zero-boundary trial to the *free*
physical probe model, including its norm and arbitrary dual pairing. -/
structure TrialFreeRepresentation {D : TopologicalSpace.Opens (E d)}
    (M : MappedMesh D) (k : ℕ) where
  probe : (M.pkStage k).V → FreeMappedProbe M (fun _ => k)
  pair_eq : ∀ v : (M.pkStage k).V, ∀ z : H01 D,
    freeMappedPair (probe v) z = H01_dirichlet D v.val z
  sup_eq : ∀ v : (M.pkStage k).V,
    freeMappedSup (probe v) = physicalEssentialSup D v.val

def mappedTrialFreeProbe {D : TopologicalSpace.Opens (E d)}
    (M : MappedMesh D) (k : ℕ) (u : (M.pkStage k).V) :
    FreeMappedProbe M (fun _ => k) where
  value := restrictL2 (D : Set (E d)) (H01_value D u.val)
  gradient := restrictL2 (D : Set (E d)) (H01_gradient D u.val)
  polynomial := by
    intro i
    obtain ⟨c, hc⟩ := (mem_fullMappedP_iff D (fun _ : Fin M.n => k) M.T u.val).mp u.property i
    have hr := (restrictL2_coeFn (D : Set (E d)) (H01_value D u.val)).filter_mono
      (ae_mono (Measure.restrict_mono_set volume
        (show (M.T i).cell ∩ (D : Set (E d)) ⊆ D from inter_subset_right)))
    have hp := hc.filter_mono (ae_mono (Measure.restrict_mono_set volume (show (M.T i).cell ∩ (D : Set (E d)) ⊆ (M.T i).cell from inter_subset_left)))
    exact ⟨c, hr.trans hp⟩
  weak := by
    intro φ v
    calc
      (∫ x in (D : Set (E d)),
          restrictL2 (D : Set (E d)) (H01_value D u.val) x * fderiv ℝ φ x v) =
          ∫ x in (D : Set (E d)), H01_value D u.val x * fderiv ℝ φ x v := by
        apply integral_congr_ae
        filter_upwards [restrictL2_coeFn (D : Set (E d)) (H01_value D u.val)] with x hx
        rw [hx]
      _ = -(∫ x in (D : Set (E d)), inner ℝ (H01_gradient D u.val x) v * φ x) :=
        H01_integral_gradient_test D u.val φ v
      _ = -(∫ x in (D : Set (E d)),
          inner ℝ (restrictL2 (D : Set (E d)) (H01_gradient D u.val) x) v * φ x) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [restrictL2_coeFn (D : Set (E d)) (H01_gradient D u.val)] with x hx
        rw [hx]

theorem mappedTrial_freeRepresentation {D : TopologicalSpace.Opens (E d)}
    (M : MappedMesh D) (k : ℕ) : Nonempty (TrialFreeRepresentation M k) := by
  refine ⟨{ probe := mappedTrialFreeProbe M k, pair_eq := ?_, sup_eq := ?_ }⟩
  · intro u z
    rw [H01_dirichlet_eq_setIntegral]
    change (∫ x in (D : Set (E d)),
      inner ℝ (restrictL2 (D : Set (E d)) (H01_gradient D u.val) x) (H01_gradient D z x)) = _
    apply integral_congr_ae
    filter_upwards [restrictL2_coeFn (D : Set (E d)) (H01_gradient D u.val)] with x hx
    rw [hx]
  · intro u
    exact eLpNorm_congr_ae (restrictL2_coeFn (D : Set (E d)) (H01_value D u.val))

end RitzPk.Completion.Geometry
