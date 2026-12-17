import RitzPk.Completion.Geometry.HostHighCompletion
import RitzPk.Completion.Geometry.HostDyadicRadius

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Metric
open scoped Classical ENNReal Distributions

variable {d : ℕ}

/-- The lower comparison uses a = csmall/(2*c), which is deliberately
weaker than its square root and simplifies the uniform constant ledger. -/
theorem high_radius_input_scale (c csmall h s r : ℝ)
    (hc : 0<c) (hsmall : 0<csmall) (hsmallc : csmall≤c)
    (hh : 0<h) (hs : 0<s)
    (hrlo : (csmall*h^2/s)/2≤r) (hrhi : r≤csmall*h^2/s) :
    let a := csmall/(2*c)
    let u := Real.sqrt (r*s/c)
    0<a ∧ a≤1 ∧ 0<u ∧ u≤h ∧ a*h≤u ∧ c*u^2/s=r := by
  dsimp only
  let a : ℝ := csmall/(2*c)
  let u : ℝ := Real.sqrt (r*s/c)
  have ha : 0<a := div_pos hsmall (mul_pos (by norm_num) hc)
  have ha1 : a≤1 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hc)).mpr
    linarith
  have hr : 0<r := (half_pos (div_pos (mul_pos hsmall (sq_pos_of_pos hh)) hs)).trans_le hrlo
  have hrs : 0<r*s/c := div_pos (mul_pos hr hs) hc
  have hu : 0<u := Real.sqrt_pos.mpr hrs
  have husq : u^2=r*s/c := Real.sq_sqrt hrs.le
  have hrsm : csmall*h^2/2≤r*s := by
    have hx := mul_le_mul_of_nonneg_right hrlo hs.le
    have he : ((csmall*h^2/s)/2)*s=csmall*h^2/2 := by
      field_simp [hs.ne']
    rwa [he] at hx
  have hrsM : r*s≤csmall*h^2 := (le_div_iff₀ hs).mp hrhi
  have huhi : u≤h := by
    apply (sq_le_sq₀ hu.le hh.le).mp
    rw [husq]
    apply (div_le_iff₀ hc).mpr
    exact hrsM.trans (by nlinarith [sq_nonneg h])
  have ha_sq : a^2≤a := by nlinarith
  have hulo : a*h≤u := by
    apply (sq_le_sq₀ (mul_nonneg ha.le hh.le) hu.le).mp
    calc
      (a*h)^2=a^2*h^2 := by ring
      _≤a*h^2 := mul_le_mul_of_nonneg_right ha_sq (sq_nonneg h)
      _=(csmall*h^2/2)/c := by dsimp [a]; field_simp [hc.ne']
      _≤(r*s)/c := div_le_div_of_nonneg_right hrsm hc.le
      _=u^2 := husq.symm
  have heq : c*u^2/s=r := by
    rw [husq]
    field_simp [hc.ne',hs.ne'] <;> ring
  exact ⟨ha,ha1,hu,huhi,hulo,heq⟩

/-- Every original physical output is retained. Only the input h and
its two uniform constants are compared; no Ritz conjugacy is used. -/
def transfer_high_completion_input
    (H : NormalizedHost d) (k : ℕ) (h u s a c C κref κphys : ℝ)
    (hh : 0<h) (hu : 0<u) (hs : 0<s)
    (ha : 0<a) (ha1 : a≤1) (halower : a*h≤u)
    (hc : 0<c) (hC : 0<C)
    (D : HostCompletion H k u s c C κref κphys) :
    HostCompletion H k h s (c*a^3) (C/a) κref κphys where
  sub := D.sub
  shapeRef := D.shapeRef
  shapePhys := D.shapePhys
  w := D.w
  z := D.z
  unit := D.unit
  signal := D.signal
  sourceEnergy := by
    apply D.sourceEnergy.trans
    calc
      C*s/u≤C*s/(a*h) :=
        div_le_div_of_nonneg_left (mul_nonneg hC.le hs.le) (mul_pos ha hh) halower
      _=(C/a)*s/h := by field_simp [ha.ne',hh.ne']
  minReference := by
    apply le_trans _ D.minReference
    calc
      (c*a^3)*h^3/s=c*(a*h)^3/s := by ring
      _≤c*u^3/s := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ha.le hh.le) halower 3)
          hc.le) hs.le
  reaction := by
    intro v hv
    apply (D.reaction v hv).trans
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    apply (le_div_iff₀ ha).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left ha1 hC.le

/-- Uniform high completion for every radius in the half-target band.
Choose csmall before the host and h,s. In particular the largest dyadic
radius supplied by exists_host_dyadic_radius satisfies this same band.
The high test is the actual inverse moment at that radius with the
original threshold epsilon*h, and the signal remains the original s. -/
theorem exists_highCompletion_uniform_radius_band (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (Q : TopologicalSpace.Opens (E d)) (B : BoundaryFittedMesh Q)
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hQ : (Q : Set (E d))=interior (affineBasisHull b))
    (L ε s₀ : ℝ) (hL : 0<L) (hε : 0<ε) (hs₀ : 0<s₀) :
    ∃ p : E d, ∃ Rphys cr c C κref κphys : ℝ,
      p∈(Q : Set (E d)) ∧ 0<Rphys ∧ 0<cr ∧ 0<c ∧ 0<C ∧
      0<κref ∧ 0<κphys ∧
      ∀ csmall : ℝ, 0<csmall → csmall≤cr →
      ∀ H : NormalizedHost d, H.refDomain=Q → HEq H.referenceMesh B →
      (H.U : Set (E d))=interior H.chart.cell →
      MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell) →
      MapsTo H.chart.inverse (interior H.chart.cell) (interior H.chart.refCell) →
      H.L≤L → ∀ h s : ℝ, 0<h → h≤1 → s₀≤s →
      ∀ r : ℝ, (csmall*h^2/s)/2≤r → r≤csmall*h^2/s →
      (ε*h)^2<rawInverseOscillation H.chart (H.chart.forward p) Rphys r →
      Nonempty (HostCompletion H k h s
        (c*(csmall/(2*cr))^3) (C/(csmall/(2*cr))) κref κphys) := by
  obtain ⟨p,Rphys,cr,c,C,κref,κphys,hp,hR,hcr,hc,hC,hκref,hκphys,hproduce⟩ :=
    exists_highCompletion_uniform hd k hk Q B b hQ L ε s₀ hL hε hs₀
  refine ⟨p,Rphys,cr,c,C,κref,κphys,hp,hR,hcr,hc,hC,hκref,hκphys,?_⟩
  intro csmall hsmall hsmallc H hRef hMesh hU hF hG hHL h s hh hh1 hs r hrlo hrhi hosc
  have hspos : 0<s := hs₀.trans_le hs
  let a : ℝ := csmall/(2*cr)
  let u : ℝ := Real.sqrt (r*s/cr)
  obtain ⟨ha,ha1,hu,huh,hau,heq⟩ :=
    high_radius_input_scale cr csmall h s r hcr hsmall hsmallc hh hspos hrlo hrhi
  have hthreshold : (ε*u)^2≤(ε*h)^2 :=
    (sq_le_sq₀ (mul_nonneg hε.le hu.le) (mul_nonneg hε.le hh.le)).mpr
      (mul_le_mul_of_nonneg_left huh hε.le)
  have hosc' : (ε*u)^2<rawInverseOscillation H.chart (H.chart.forward p) Rphys (cr*u^2/s) := by
    rw [heq]
    exact hthreshold.trans_lt hosc
  obtain ⟨D⟩ := hproduce H hRef hMesh hU hF hG hHL u s hu (huh.trans hh1) hs hosc'
  exact ⟨transfer_high_completion_input H k h u s a c C κref κphys
    hh hu hspos ha ha1 hau hc hC D⟩

end RitzPk.Completion.Geometry.Host
