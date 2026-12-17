import RitzPk.Completion.Geometry.HostHighRadiusTransfer

/-!
# Fixed coarse geometry before the low-branch threshold

The original high constructor chooses its coarse reference mesh before
using epsilon, but its public existential placed the physical radius
after epsilon. This producer exposes the actual order of construction:
the reference point and physical radius are fixed first, with uniform
physical clearance; only then may epsilon and the signal floor be chosen.

The proof uses the same actual coarse mesh, its complete central stars,
and exists_highCompletion_on_coarse_reference. The radius-band transfer
retains the same source, entire dual and arbitrary physical free reaction.
No low completion, branch decision or desired conclusion is a premise.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Metric
open scoped Classical NNReal ENNReal Distributions

variable {d : ℕ}

/-- Actual nonlinear clearance for the fixed complete central cell.
Both physical inclusions concern the same image and the same radius. -/
theorem coarse_reference_uniform_physical_ball
    (H : NormalizedHost d) (R : BoundaryFittedMesh H.refDomain)
    (hQ : (H.refDomain : Set (E d))=interior H.chart.refCell)
    (hU : (H.U : Set (E d))=interior H.chart.cell)
    (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))
    (L : ℝ) (hL : 0<L) (hHL : H.L≤L)
    (t : simplicialTopCells R.complex) (p : E d) (ρ : ℝ) (hρ : 0<ρ)
    (hcentral : simplicialTopCellHull R.complex t⊆(H.refDomain : Set (E d)))
    (hinner : closedBall p (16*ρ)⊆interior (simplicialTopCellHull R.complex t)) :
    ball (H.chart.forward p) (4*(ρ/L))⊆interior H.chart.cell ∧
      ball (H.chart.forward p) (4*(ρ/L))⊆
        H.chart.forward '' simplicialTopCellHull R.complex t := by
  have hmetric := normalized_class_biLipschitz H hL hHL
  have hlarge := image_closedBall_subset_interior H.chart hmetric hF
    (subdivisionCarrier_subset H R t) (simplicialTopCellHull_isCompact R.complex t)
    (by positivity : 0<16*ρ) (hinner.trans interior_subset)
  have hsmall : 4*(ρ/L)≤(16*ρ)/(2*L) := by
    apply (le_div_iff₀ (mul_pos (by norm_num) hL)).mpr
    field_simp [hL.ne']
    nlinarith
  have hball : ball (H.chart.forward p) (4*(ρ/L))⊆
      interior (H.chart.forward '' simplicialTopCellHull R.complex t) :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall hsmall)).trans hlarge
  have himage : H.chart.forward '' simplicialTopCellHull R.complex t⊆
      interior H.chart.cell := by
    rintro _ ⟨x,hx,rfl⟩
    exact hF (hQ ▸ hcentral hx)
  exact ⟨hball.trans (interior_subset.trans himage),hball.trans interior_subset⟩

/-- Geometry precedes epsilon literally in this statement. The fixed
point and radius can therefore be supplied to the low producer before
its epsilon is passed back to the high producer. The high branch accepts
any smaller common target and every radius in its half-target band. -/
theorem exists_highCompletion_geometryFirst
    (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (Q : TopologicalSpace.Opens (E d)) (B : BoundaryFittedMesh Q)
    (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (hQ : (Q : Set (E d))=interior (affineBasisHull b))
    (L : ℝ) (hL : 0<L) :
    ∃ p : E d, ∃ Rphys : ℝ, p∈(Q : Set (E d)) ∧ 0<Rphys ∧
      (∀ H : NormalizedHost d, H.refDomain=Q →
        (H.U : Set (E d))=interior H.chart.cell →
        MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell) →
        H.L≤L →
        ball (H.chart.forward p) (4*Rphys)⊆interior H.chart.cell) ∧
      ∀ ε s₀ : ℝ, 0<ε → 0<s₀ →
      ∃ cr c C κref κphys : ℝ,
        0<cr ∧ 0<c ∧ 0<C ∧ 0<κref ∧ 0<κphys ∧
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
  obtain ⟨R,t₀,t,p,ρ,r,Bnode,Dref,hρ,hr,hBnode,hDref,htrace,ht,
    hstar,hstarCompact,href,hvertices,hdiam,hshape,hmin,hinner⟩ :=
    coarse_reference_data_exists (show 0<d by omega) b B hQ
  let Rphys : ℝ := ρ/L
  let κref : ℝ := Dref/r
  have hRphys : 0<Rphys := div_pos hρ hL
  have hκref : 0<κref := div_pos hDref hr
  have hcentral : simplicialTopCellHull R.complex t⊆(Q : Set (E d)) := by
    have hne : t.val.Nonempty := Finset.card_pos.mp (by rw [t.property.2]; omega)
    obtain ⟨v,hv⟩ := hne
    exact hstar t ⟨v,hv,hv⟩
  have hp : p∈(Q : Set (E d)) := hcentral
    (interior_subset (hinner (mem_closedBall_self (by positivity : 0≤16*ρ))))
  have hclosure := reference_closure_eq_basis_hull b hQ
  refine ⟨p,Rphys,hp,hRphys,?_,?_⟩
  · intro H hRef hU hF hHL
    cases hRef
    have hQH : (H.refDomain : Set (E d))=interior H.chart.refCell := by
      rw [H.refEq,hclosure]
      exact hQ
    exact (coarse_reference_uniform_physical_ball H R hQH hU hF L hL hHL
      t p ρ hρ hcentral hinner).1
  · intro ε s₀ hε hs₀
    obtain ⟨cr,c,C,κphys,hcr,hc,hC,hκphys,hproduce⟩ :=
      exists_highCompletion_on_coarse_reference hd k hk r Bnode Dref Rphys
        R.minDiameter κref ε s₀ hr hBnode.le hRphys hmin hκref hε hs₀
        ⟨L,hL.le⟩ hL
    refine ⟨cr,c,C,κref,κphys,hcr,hc,hC,hκref,hκphys,?_⟩
    intro csmall hsmall hsmallc H hRef hMesh hU hF hG hHL h s hh hh1 hs ractual hrlo hrhi hosc
    cases hRef
    have hMeshEq : H.referenceMesh=B := eq_of_heq hMesh
    subst B
    have hQH : (H.refDomain : Set (E d))=interior H.chart.refCell := by
      rw [H.refEq,hclosure]
      exact hQ
    have hdiamH : diam H.chart.refCell≤Dref := by
      rw [H.refEq]
      exact hdiam
    obtain ⟨hball,hballCell⟩ := coarse_reference_uniform_physical_ball H R
      hQH hU hF L hL hHL t p ρ hρ hcentral hinner
    have hballU : ball (H.chart.forward p) (4*Rphys)⊆(H.U : Set (E d)) := by
      rw [hU]
      exact hball
    have hspos : 0<s := hs₀.trans_le hs
    let a : ℝ := csmall/(2*cr)
    let u : ℝ := Real.sqrt (ractual*s/cr)
    obtain ⟨ha,ha1,hu,huh,hau,heq⟩ :=
      high_radius_input_scale cr csmall h s ractual hcr hsmall hsmallc hh hspos hrlo hrhi
    have hthreshold : (ε*u)^2≤(ε*h)^2 :=
      (sq_le_sq₀ (mul_nonneg hε.le hu.le) (mul_nonneg hε.le hh.le)).mpr
        (mul_le_mul_of_nonneg_left huh hε.le)
    have hosc' : (ε*u)^2<rawInverseOscillation H.chart (H.chart.forward p) Rphys (cr*u^2/s) := by
      rw [heq]
      exact hthreshold.trans_lt hosc
    obtain ⟨D⟩ := hproduce H R hQH hU hF hG t.val hstar href hvertices hHL
      hdiamH hshape (le_refl R.minDiameter) htrace t (Finset.Subset.refl _)
      (H.chart.forward p) hballU hballCell u s hu (huh.trans hh1) hs hosc'
    exact ⟨transfer_high_completion_input H k h u s a c C κref κphys
      hh hu hspos ha ha1 hau hc hC D⟩

end RitzPk.Completion.Geometry.Host
