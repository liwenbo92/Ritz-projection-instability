import RitzPk.Completion.Geometry.HostLowShellPrescribedBoundary
import RitzPk.Completion.Geometry.HostLowProbeCompletion

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Metric
open scoped Classical ENNReal Distributions

variable {d : ℕ}

theorem lowShell_target_radius_le {cr a s₀ h s r : ℝ}
    (hcr : 0≤cr) (ha : 0≤a) (hs₀ : 0<s₀) (hh : 0<h) (hh1 : h≤1)
    (hs : s₀≤s) (hstruct : cr≤a*s₀) (hr : r≤cr*h^2/s) : r≤a := by
  have hspos : 0<s := hs₀.trans_le hs
  apply hr.trans
  apply (div_le_iff₀ hspos).mpr
  calc
    cr*h^2≤cr := by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ hh.le hh1) hcr
    _≤a*s₀ := hstruct
    _≤a*s := mul_le_mul_of_nonneg_left hs ha

/-- Actual low-H10 output with the original full physical contract.
The new radius cap only shrinks the fixed target coefficient, never the
already selected radius after inspecting the oscillation branch. -/
theorem exists_lowCompletion_uniform_radius_band (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (Q : TopologicalSpace.Opens (E d)) (B : BoundaryFittedMesh Q)
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hQ : (Q : Set (E d))=interior (affineBasisHull b))
    (q : E d) (hq : q∈(Q : Set (E d)))
    (L R RQ C₀ s₀ Cm Cz Cw Cr κ : ℝ)
    (hL : 1≤L) (hR : 0<R) (hRQ : 0<RQ) (hC₀ : 0<C₀)
    (hs₀ : 0<s₀) (hCm : 0<Cm) (hCz : 0≤Cz) (hCw : 0≤Cw)
    (hCr : 0<Cr) (hκ : 0<κ)
    (hQball : closure (Q : Set (E d))⊆ball (0 : E d) RQ)
    (hlarge : L^2*RQ≤C₀) (hC₀R : R≤C₀) :
    ∃ ε crMax cScale C κref κphys : ℝ,
      0<ε ∧ 0<crMax ∧ 0<cScale ∧ 0<C ∧ 0<κref ∧ 0<κphys ∧
      ∀ cr : ℝ, 0<cr → cr≤crMax →
      ∀ H : NormalizedHost d, H.refDomain=Q → HEq H.referenceMesh B →
      (H.U : Set (E d))=interior H.chart.cell →
      MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell) →
      MapsTo H.chart.inverse (interior H.chart.cell) (interior H.chart.refCell) →
      H.L≤L →
      ∀ center : E d, ball center (4*R)⊆interior H.chart.cell →
      ∀ (h s : ℝ) (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ),
      I.boundaryTemplate=B →
      ∀ r : ℝ, (cr*h^2/s)/2≤r → r≤cr*h^2/s →
      rawInverseOscillation H.chart center R r≤(ε*h)^2 →
      Nonempty (HostCompletion H k h s (cScale*cr) C κref κphys) := by
  have hLpos : 0<L := zero_lt_one.trans_le hL
  have hclosure : closure (Q : Set (E d))=affineBasisHull b := by
    rw [hQ]
    exact Subset.antisymm
      (closure_minimal interior_subset (affineBasisHull_isCompact b).isClosed)
      (affineBasisHull_subset_closure_interior b)
  have hcompact : IsCompact (closure (Q : Set (E d))) := by
    rw [hclosure]
    exact affineBasisHull_isCompact b
  obtain ⟨σcap,cm,κref,hcap,hcap1,hcm,hκref,hmesh⟩ := exists_lowShell_prescribedBoundary
    (show 0<d by omega) b hQ B q hq L (R/L) Cm κ hLpos (div_pos hR hLpos) hCm hκ
  obtain ⟨ε,C,hε,hC,hphysical⟩ := exists_lowPhysical_completion_on_inserted_mesh
    hd k hk Q hcompact L R RQ C₀ s₀ Cm Cz Cw Cr κ
      hL hR hRQ hC₀ hs₀ hCm hCz hCw hCr hκ hQball hlarge hC₀R
  let crMax : ℝ := min ((σcap*C₀)*s₀) ((R/4)*s₀)
  let cScale : ℝ := cm/(2*C₀)
  let κphys : ℝ := 2*L^2*κref
  have hcrMax : 0<crMax := lt_min (by positivity) (by positivity)
  have hcScale : 0<cScale := div_pos hcm (by positivity)
  have hκphys : 0<κphys := by dsimp only [κphys]; positivity
  refine ⟨ε,crMax,cScale,C,κref,κphys,hε,hcrMax,hcScale,hC,hκref,hκphys,?_⟩
  intro cr hcr hcrMaxBound H hRef hBoundary hU hF hG hHL center hB4 h s I hI r hrlo hrhi hosc
  cases hRef
  have hBoundaryEq : H.referenceMesh=B := eq_of_heq hBoundary
  subst hBoundaryEq
  have hRefHull : H.chart.refCell=affineBasisHull b := H.refEq.trans hclosure
  have hQH : (H.refDomain : Set (E d))=interior H.chart.refCell := by
    rw [hRefHull]
    exact hQ
  have hspos : 0<s := hs₀.trans_le I.signalLower
  have hr : 0<r := (half_pos (div_pos (mul_pos hcr (sq_pos_of_pos I.hPos)) hspos)).trans_le hrlo
  have hrR : r≤R/4 := lowShell_target_radius_le hcr.le (by positivity) hs₀ I.hPos I.hLeOne
    I.signalLower (hcrMaxBound.trans (min_le_right _ _)) hrhi
  have hσcap : r/C₀≤σcap := by
    apply (div_le_iff₀ hC₀).mpr
    exact lowShell_target_radius_le hcr.le (mul_nonneg hcap.le hC₀.le) hs₀ I.hPos I.hLeOne
      I.signalLower (hcrMaxBound.trans (min_le_left _ _)) hrhi
  obtain ⟨x,hx,A,hxref,hFx,hDF,hDG,hA,hAi,hclear,hpatch,hphysicalPatch,hcomplete⟩ :=
    hphysical H hHL hQH hU hF hG center hB4 r hr hrR h s I hosc
  have hclearB : closedBall (H.chart.inverse x) (R/L)⊆
      interior (affineBasisHull b) := by rw [← hRefHull]; exact hclear
  have htraceI : traceFaceSets I.mesh (frontier (H.refDomain : Set (E d)))=
      traceFaceSets H.referenceMesh (frontier (H.refDomain : Set (E d))) := by
    rw [I.boundaryFixed,hI]
  obtain ⟨F,hFtrace,hFpatch,hFcore,hFoutside,hFmin,hFshape⟩ :=
    hmesh (H.chart.inverse x) A hA hAi hclearB (r/C₀) h (div_pos hr hC₀)
      hσcap I.hPos I.hLeOne I.mesh I.shape I.minBound htraceI
  have hmin : (cScale*cr)*h^3/s≤F.minDiameter := by
    have hb := canonical_low_scale_minimum_budget cm cr C₀ h s r hcm hcr hC₀ I.hPos hspos hrlo
    have heq : (cScale*cr)*h^3/s=(cm*cr/(2*C₀))*h^3/s := by dsimp only [cScale]; ring
    rw [heq]
    exact hb.trans (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hFmin)
  exact hcomplete F hFcore hFoutside hFtrace (cScale*cr) κref hκref.le hFshape hmin

end RitzPk.Completion.Geometry.Host
