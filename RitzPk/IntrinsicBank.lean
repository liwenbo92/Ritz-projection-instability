import RitzPk.Completion.Public.IntrinsicBranches
import RitzPk.Completion.Public.SuppliedWindowClock
import RitzPk.Completion.Public.SuppliedCofinalClock

/-!
# Unrestricted exterior maps in the eventually affine-interior problem

The old mesh supplies the geometric clock and one interior affine host.
All curved exterior charts are kept unchanged. We never require a
compatible parametrization across exterior facets.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.AffineInterior
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ ell : ℝ}

def supply (B : AffineInteriorFamily Ω κ) (hκ : 0 < κ) : SuppliedMappedFamily Ω where
  domain := fun _ => Ω
  mesh := B.mesh
  inside := fun _ => le_rfl
  shape := κ
  shape_pos := hκ
  shapeBound := B.shape
  faceToFace := B.faceToFace
  individuallyBiLipschitz := B.chartBiLipschitz
  fine := B.fine

structure Constants (Ω : TopologicalSpace.Opens (E d)) (ell : ℝ) where
  C : StructuralConstants d Ω
  a : ℝ
  ha : 0 < a
  ha1 : a ≤ 1
  τ : ℝ
  hτ : 0 < τ
  hτ1 : τ < 1
  E₀ : ℝ
  hE : 0 ≤ E₀
  β : ℝ
  hβ : 0 < β
  energy : C.sourceEnergy = Real.sqrt (E₀*ell^(d-2))

structure Row (M : MappedMesh Ω) (k : ℕ) (P : Constants Ω ell) (j : ℕ) where
  R : IntrinsicOneHostReplacement M
  affine : M.WholeMapAffine R.host
  shape : R.mesh.ShapeBound P.C.shape
  lower : P.a*M.minDiameter*P.τ^j ≤ R.mesh.minDiameter
  cert : SignedStageCertificate (R.mesh.pkStage k) P.C.support (P.C.signal*P.C.growth^j) 1
  positive : ∀ x, 0 ≤ cert.input x
  energy : ‖H01_gradient Ω (H01_test Ω cert.input)‖^2 ≤
    P.E₀*M.maxDiameter^(d-2)*P.β^j

theorem Row.growth {M : MappedMesh Ω} {P : Constants Ω ell} {j : ℕ}
    (Q : Row M k P j) (hd : 2 ≤ d) :
    P.C.signal*P.C.growth^j ≤ (Q.cert.output hd).toReal := by
  simpa only [div_one] using (Q.cert.output_bound hd zero_lt_one).2

theorem Row.decay {M : MappedMesh Ω} {P : Constants Ω ell} {j : ℕ}
    (Q : Row M k P j) (hd : 3 ≤ d) (hell : 0 < ell)
    (ht : 0 ≤ log₂ (ell/M.maxDiameter))
    (hgate : (max (log₂ P.β) 0+2)*(j:ℝ) ≤ log₂ (ell/M.maxDiameter)) :
    ‖H01_gradient Ω (H01_test Ω Q.cert.input)‖ ≤ P.C.sourceEnergy*(1/2 : ℝ)^j := by
  have hH := (Completion.Geometry.FixedChart.diameters_pos (by omega) M).2
  have he : (1:ℝ) ≤ (d-2:ℕ) := by exact_mod_cast (show 1 ≤ d-2 by omega)
  rw [P.energy]
  apply norm_decay_of_squared_energy
    (delta := M.maxDiameter) (t := log₂ (ell/M.maxDiameter)) (q := 0)
    (d-2) j (norm_nonneg _) P.hE hell P.hβ
  · simpa only [add_zero] using (recover_smaller_scale hell hH).symm
  · exact Q.energy
  · have hh := mul_le_mul_of_nonneg_right he ht
    simpa only [add_zero] using hgate.trans (by simpa only [one_mul] using hh)

structure Bank (B : AffineInteriorFamily Ω κ) (k : ℕ) (P : Constants Ω ell) where
  onset : ℕ
  replace : ∀ m, onset ≤ m → ∀ j, Row (B.mesh m) k P j

end RitzPk.AffineInterior
