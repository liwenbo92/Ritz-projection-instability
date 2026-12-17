import RitzPk.Completion.Core.CanonicalInputs
import RitzPk.Completion.Geometry.HostTransport
import RitzPk.Completion.Geometry.CalibratedClocks

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedFamily
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped Classical Distributions ENNReal

variable {d k : ℕ} (S : EnclosedSeed d k) (hk : 0<k)
  (I : S.CanonicalInputs hk)

/-- All analytic constants, including the positive signal floor, are
fixed before the source depth and the varying normalized host. -/
def canonicalBounds : CanonicalHostBounds where
  s₀ := I.signal
  Cm := I.minimum
  Cz := I.dualEnergy
  Cw := I.sourceGradient
  Cr := I.reaction
  κ := I.shape
  s₀_pos := I.signal_pos
  Cm_pos := I.minimum_pos
  Cz_pos := I.dualEnergy_pos
  Cw_pos := I.sourceGradient_pos
  Cr_pos := I.reaction_pos
  κ_pos := I.shape_pos

/-- Same actual data, fixed floor and fixed whole-hull boundary template.
The inherited input's old template field is not used as hidden evidence. -/
def canonicalInput (J : ℕ) : CanonicalHostInput S.geometry.outer k
    (I.ratio^(2*(I.intercept+I.slope*J))) (I.signal*I.growth^J)
    I.signal I.minimum I.dualEnergy I.sourceGradient I.reaction I.shape where
  mesh := (I.input J).mesh
  boundaryTemplate := S.geometry.completedMesh 0
  boundaryFixed := by
    rw [I.actualMesh J]
    exact S.geometry.completedMesh_boundary_eq _ 0
  bounded := (I.input J).bounded
  shape := (I.input J).shape
  hPos := (I.input J).hPos
  hLeOne := (I.input J).hLeOne
  minBound := (I.input J).minBound
  w := (I.input J).w
  z := (I.input J).z
  unit := (I.input J).unit
  actualSignal := (I.input J).actualSignal
  signalLower := by
    have hpow : 1≤I.growth^J := one_le_pow₀ I.growth_gt_one.le
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow I.signal_pos.le
  signalPos := I.signal_pos
  dualEnergy := (I.input J).dualEnergy
  gradientFinite := (I.input J).gradientFinite
  sourceGradient := (I.input J).sourceGradient
  fullReaction := (I.input J).fullReaction

@[simp] theorem canonicalInput_mesh (J : ℕ) :
    (canonicalInput S hk I J).mesh=(I.input J).mesh := rfl

@[simp] theorem canonicalInput_source (J : ℕ) :
    (canonicalInput S hk I J).w=(I.input J).w := rfl

@[simp] theorem canonicalInput_dual (J : ℕ) :
    ((canonicalInput S hk I J).z : H01 S.geometry.outer)=((I.input J).z : H01 S.geometry.outer) := rfl

@[simp] theorem canonicalInput_template (J : ℕ) :
    (canonicalInput S hk I J).boundaryTemplate=S.geometry.completedMesh 0 := rfl

theorem uniform_canonical_host_completions (hd : 2≤d)
    (L : ℝ) (hL : 1≤L) :
    ∃ c C κref κphys : ℝ, 0<c ∧ 0<C ∧ 0<κref ∧ 0<κphys ∧
      ∀ H : SignedHostClass S.geometry.outer (S.geometry.completedMesh 0) L,
        ∀ J : ℕ, Nonempty (HostCompletion H.host k
          (I.ratio^(2*(I.intercept+I.slope*J)))
          (I.signal*I.growth^J) c C κref κphys) := by
  obtain ⟨c,C,κref,κphys,hc,hC,hκref,hκphys,hproduce⟩ :=
    exists_signed_host_completion hd k (by omega) S.geometry.outer
      (S.geometry.completedMesh 0) (canonicalBounds S hk I) L hL
  refine ⟨c,C,κref,κphys,hc,hC,hκref,hκphys,?_⟩
  intro H J
  exact hproduce H _ _ (canonicalInput S hk I J) rfl

/-- Positive constants and the distinct nonlinear bases precede every
later normalized host and literal source depth. No bounded returned dual
is inferred. The energy estimate is a norm, not its square. -/
theorem uniform_canonical_host_bases (hd : 2≤d) (L : ℝ) (hL : 1≤L) :
    ∃ c C κref κphys minimum energy ρ B : ℝ,
      0<c ∧ 0<C ∧ 0<κref ∧ 0<κphys ∧ 0<minimum ∧ 0<energy ∧
      0<ρ ∧ ρ<1 ∧ 1<B ∧
      ρ=I.ratio^(6*I.slope)/I.growth ∧
      B=I.growth/I.ratio^(2*I.slope) ∧
      ∀ H : SignedHostClass S.geometry.outer (S.geometry.completedMesh 0) L,
        ∀ J : ℕ, ∃ P : HostCompletion H.host k
          (I.ratio^(2*(I.intercept+I.slope*J)))
          (I.signal*I.growth^J) c C κref κphys,
          minimum*ρ^J≤P.sub.refMesh.minDiameter ∧
          ‖H01_gradient H.host.U (H01_test H.host.U P.w)‖≤energy*B^J := by
  obtain ⟨c,C,κref,κphys,hc,hC,hκref,hκphys,hproduce⟩ :=
    uniform_canonical_host_completions S hk I hd L hL
  let ρ : ℝ := I.ratio^(6*I.slope)/I.growth
  let B : ℝ := I.growth/I.ratio^(2*I.slope)
  let minimum : ℝ := c*I.ratio^(6*I.intercept)/I.signal
  let energy : ℝ := C*I.signal/I.ratio^(2*I.intercept)
  have hg : 0<I.growth := zero_lt_one.trans I.growth_gt_one
  have hρ : 0<ρ := div_pos (pow_pos I.ratio_pos _) hg
  have hρ1 : ρ<1 := (div_lt_one hg).mpr
    ((pow_le_one₀ I.ratio_pos.le I.ratio_lt_one.le).trans_lt I.growth_gt_one)
  have hB : 1<B := (one_lt_div (pow_pos I.ratio_pos _)).mpr
    ((pow_le_one₀ I.ratio_pos.le I.ratio_lt_one.le).trans_lt I.growth_gt_one)
  have hminimum : 0<minimum := div_pos (mul_pos hc (pow_pos I.ratio_pos _)) I.signal_pos
  have henergy : 0<energy := div_pos (mul_pos hC I.signal_pos) (pow_pos I.ratio_pos _)
  refine ⟨c,C,κref,κphys,minimum,energy,ρ,B,hc,hC,hκref,hκphys,
    hminimum,henergy,hρ,hρ1,hB,rfl,rfl,?_⟩
  intro H J
  obtain ⟨P⟩ := hproduce H J
  have heq := nonlinear_host_bases I.ratio I.signal c C I.growth
    I.intercept I.slope J I.ratio_pos I.signal_pos hg
  have hminEq : c*(I.ratio^(2*(I.intercept+I.slope*J)))^3/
      (I.signal*I.growth^J)=minimum*ρ^J := by
    simpa only [calibratedDepth,minimum,ρ] using heq.1
  have henergyEq : C*(I.signal*I.growth^J)/
      I.ratio^(2*(I.intercept+I.slope*J))=energy*B^J := by
    simpa only [calibratedDepth,energy,B] using heq.2
  exact ⟨P,hminEq ▸ P.minReference,henergyEq ▸ P.sourceEnergy⟩

end RitzPk.Completion.Geometry.SuppliedFamily
