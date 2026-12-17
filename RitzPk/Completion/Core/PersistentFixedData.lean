import RitzPk.Completion.Core.Domains
import RitzPk.Completion.Core.SignedCertificates

/-!
# Actual data returned by a persistent fixed-realization construction

These are produced subordinate data. The unconditional fixed-realization
endpoint may use them only after its geometric and certificate producer
has been proved from the original realization and actual enclosed seed.
There is no assumed approximation or Ritz-growth field. The whole dual
belongs to the literal returned mesh, and the subdivision witnesses are
actual geometric maps for every later polynomial degree.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter
open scoped Topology ENNReal Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- All structural data precede the refinement schedule and grading.
The lower scale coefficient may be decreased to at most one once. -/
structure Constants (Ω : TopologicalSpace.Opens (E d)) where
  support : Set (E d)
  compact : IsCompact support
  inside : support⊆(Ω:Set (E d))
  (a b rho beta signal gamma reaction shape energy : ℝ)
  a_pos : 0<a
  a_le_one : a≤1
  b_pos : 0<b
  rho_pos : 0<rho
  rho_lt_one : rho<1
  beta_nonneg : 0≤beta
  signal_pos : 0<signal
  gamma_gt_one : 1<gamma
  reaction_pos : 0<reaction
  shape_pos : 0<shape
  energy_nonneg : 0≤energy

def Constants.structural (C : Constants Ω) : StructuralConstants d Ω where
  support := C.support
  compact := C.compact
  inside := C.inside
  signal := C.signal/C.reaction
  growth := C.gamma
  shape := C.shape
  sourceEnergy := C.energy
  signal_pos := div_pos C.signal_pos C.reaction_pos
  growth_gt_one := C.gamma_gt_one
  shape_pos := C.shape_pos
  sourceEnergy_nonneg := C.energy_nonneg

/-- One actual persistent history for one literal chosen level function.
Old source certificates need not survive subsequent interior refinement;
every stage carries its fresh entire-dual certificate. -/
structure History (R : FixedRealization Ω) (k : ℕ) (C : Constants Ω)
    (level : ℕ → ℕ) where
  mesh : ℕ → MappedMesh Ω
  unchanged : ∀J,FixedRefinement R (mesh J)
  refinement : ∀J l,MappedSubdivision (fun _=>l) (mesh J).T (fun _=>l) (mesh (J+1)).T
  shape : ∀J,(mesh J).ShapeBound C.shape
  minimum : ∀J,C.a*dyadic (level J)*C.rho^J≤(mesh J).minDiameter
  maximum : ∀J,(mesh J).maxDiameter≤C.b*dyadic (level J)
  certificate : ∀J,SignedStageCertificate ((mesh J).pkStage k) C.support
    (C.signal*C.gamma^J) C.reaction
  positive : ∀J x,0≤(certificate J).input x
  energySquared : ∀J,‖H01_gradient Ω (H01_test Ω (certificate J).input)‖^2≤
    C.energy^2*(dyadic (level J))^(d-2)*C.beta^J

namespace History
variable {R : FixedRealization Ω} {C : Constants Ω} {level : ℕ → ℕ}
  (H : History R k C level)

/-- This is inclusion of the actual full spaces on the same exact domain.
It follows from the displayed geometric subdivision at each step. -/
theorem fullSpace_monotone (l : ℕ) : Monotone (fun J : ℕ => (show Submodule ℝ (H01 Ω) from ((H.mesh J).pkStage l).V)) := by
  apply monotone_nat_of_le_succ
  intro J
  exact (H.refinement J l).fullSpace_le Ω

theorem original_fullSpace_le (l J : ℕ) :
    (R.mesh.pkStage l).V≤((H.mesh J).pkStage l).V :=
  (H.unchanged J).fullSpace_le l

theorem output_growth (hd : 2≤d) (J : ℕ) :
    C.structural.signal*C.structural.growth^J≤((H.certificate J).output hd).toReal := by
  have h := ((H.certificate J).output_bound hd C.reaction_pos).2
  change (C.signal/C.reaction)*C.gamma^J≤_
  convert h using 1 <;> ring

end History

end RitzPk.Completion.PersistentFixed
