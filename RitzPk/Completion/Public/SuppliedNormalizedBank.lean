import RitzPk.Completion.Public.SuppliedMeshesInterface

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedNormalized
open RitzMain.Analysis.Sobolev Set MeasureTheory Metric
open scoped ENNReal Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def hostSize (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B) (m : ℕ) : ℝ :=
  diam ((B.mesh m).T (N.host m)).cell

structure InsertionConstants where
  (alpha rho energy normBase signal gamma reaction shape : ℝ)
  alpha_pos : 0<alpha
  alpha_le_one : alpha≤1
  rho_pos : 0<rho
  rho_lt_one : rho<1
  energy_pos : 0<energy
  normBase_gt_one : 1<normBase
  signal_pos : 0<signal
  gamma_gt_one : 1<gamma
  reaction_pos : 0<reaction
  shape_pos : 0<shape

structure Insertion (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B)
    (k : ℕ) (C : InsertionConstants) (m n : ℕ) where
  replacement : OneHostReplacement (B.mesh m)
  host_eq : replacement.host=N.host m
  certificate : SignedStageCertificate (replacement.mesh.pkStage k) N.compact
    (C.signal*C.gamma^n) C.reaction
  positive : ∀ x,0≤certificate.input x
  shape : replacement.mesh.ShapeBound C.shape
  minimum : min (B.mesh m).minDiameter
    (C.alpha*hostSize B N m*C.rho^n)≤replacement.mesh.minDiameter
  energy : ‖H01_gradient (B.domain m) (H01_test (B.domain m) certificate.input)‖^2≤
    (hostSize B N m)^(d-2)*(C.energy*C.normBase^n)^2

/-- All constants and the useful tail precede any grading request or
source-depth clock. Every sufficiently late original member is available. -/
structure InsertionBank (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B)
    (k : ℕ) (hd : 2≤d) where
  constants : InsertionConstants
  onset : ℕ
  supportInside : ∀ m,onset≤m → N.compact⊆(B.domain m:Set (E d))
  insert : ∀ m,onset≤m → ∀ n,Insertion B N k constants m n

end RitzPk.Completion.Public.SuppliedNormalized
