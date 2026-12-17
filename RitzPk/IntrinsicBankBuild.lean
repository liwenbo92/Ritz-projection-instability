import RitzPk.IntrinsicBank

/-!
# A single affine-interior host for every canonical depth

The minimum is controlled relative to the old minimum. The bound on
the squared source norm uses the old maximum. Both are valid at stage zero.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.AffineInterior
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ ell : ℝ}

theorem lower_minimum {a τ μ H μ' : ℝ} {A b j : ℕ} (ha : 0 < a)
    (hτ : 0 < τ) (ht : τ < 1) (hμ : 0 < μ) (hH : μ ≤ H)
    (h : min μ (a*H*τ^(2*(A+b*j))) ≤ μ') :
    min 1 (a*τ^(2*A))*μ*(AffineInsertionScale.ratio τ b)^j ≤ μ' := by
  let s := min 1 (a*τ^(2*A))
  have hs : 0 < s := by unfold s; positivity
  have hr := AffineInsertionScale.ratio_pos b hτ
  apply le_trans _ h
  apply le_min
  · have hr' : AffineInsertionScale.ratio τ b ≤ 1 := pow_le_one₀ hτ.le ht.le
    exact (mul_le_of_le_one_right (mul_nonneg hs.le hμ.le) (pow_le_one₀ hr.le hr')).trans
      (mul_le_of_le_one_left hμ.le (min_le_left _ _))
  · refine le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (min_le_right 1 _) hH hμ.le (by positivity : 0 ≤ a*τ^(2*A)))
      (pow_nonneg hr.le j)) ?_
    rw [AffineInsertionScale.depth_power_factor]
    unfold AffineInsertionScale.ratio
    exact le_of_eq (by ring)

theorem build (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (S : EnclosedSeed d k) (κ : ℝ) (hκ : 0 < κ)
    (Ω : TopologicalSpace.Opens (E d)) (hne : (Ω : Set (E d)).Nonempty) (ell : ℝ) :
    ∃ P : Constants Ω ell, ∀ B : AffineInteriorFamily Ω κ, Nonempty (Bank B k P) := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+1 := ⟨d-1,by omega⟩
  have hkp : 0<k := by omega
  obtain ⟨I⟩ := S.canonicalInputs hkp hd
  obtain ⟨center,rho,hrho,afill,bfill,kfill,Nfill,hcenter,hafill,hbfill,hkfill,hfill⟩ :=
    S.availableHostFillings hkp I κ hκ
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
  let C0 : ℝ := I.sourceGradient*
    ‖compactIndicatorL2 (closure (S.geometry.outer : Set (E (n+1))))
      (I.input 0).bounded.isCompact_closure‖
  let E0 : ℝ := rho^((n+1)-2)*(C0/I.ratio^(2*I.intercept))^2
  let beta : ℝ := AffineInsertionScale.energyBase I.ratio I.slope
  have hE0 : 0≤ E0 := mul_nonneg (pow_nonneg hrho.le _) (sq_nonneg _)
  have hbeta : 0 < beta := AffineInsertionScale.energyBase_pos I.slope I.ratio_pos
  let C : StructuralConstants (n+1) Ω := {
    support := closedBall x r
    compact := isCompact_closedBall x r
    inside := hball
    signal := I.signal/I.reaction
    growth := I.growth
    shape := max κ kfill
    sourceEnergy := Real.sqrt (E0*ell^((n+1)-2))
    signal_pos := div_pos I.signal_pos I.reaction_pos
    growth_gt_one := I.growth_gt_one
    shape_pos := hκ.trans_le (le_max_left _ _)
    sourceEnergy_nonneg := Real.sqrt_nonneg _ }
  let P : Constants Ω ell := {
    C := C
    a := min 1 (afill*I.ratio^(2*I.intercept))
    ha := lt_min zero_lt_one (mul_pos hafill (pow_pos I.ratio_pos _))
    ha1 := min_le_left _ _
    τ := AffineInsertionScale.ratio I.ratio I.slope
    hτ := AffineInsertionScale.ratio_pos I.slope I.ratio_pos
    hτ1 := AffineInsertionScale.ratio_lt_one I.ratio_pos I.ratio_lt_one I.slope_pos
    E₀ := E0
    hE := hE0
    β := beta
    hβ := hbeta
    energy := rfl }
  refine ⟨P,?_⟩
  intro B
  obtain ⟨N,host,hhost⟩ := IntrinsicHost.fixed_ball_hosts B x r hr hball
  refine ⟨⟨N,?_⟩⟩
  intro m hm j
  have ht := hhost m hm
  have hD := Completion.Geometry.FixedChart.cell_diameter_pos (by omega) (B.mesh m) (host m)
  let F := Classical.choice (hfill (B.mesh m) (host m) ht.2.1 (B.shape m (host m)) hD)
  let R := F.intrinsicReplacement hd (B.faceToFace m) ht.2.2 j
  let Z := F.mappedCertificate (B.faceToFace m) hd j
  let cert : SignedStageCertificate (R.mesh.pkStage k) P.C.support (P.C.signal*P.C.growth^j) 1 := {
    input := Z.input
    support := Z.support.trans (fun _ hy => ht.1 (interior_subset hy))
    unit := Z.unit
    dual := Z.dual
    signal_bound := Z.signal_bound
    allProbe := Z.allProbe }
  have hsize := Completion.Geometry.FixedChart.cell_diameter_bounds (B.mesh m) (host m)
  have hμ := (Completion.Geometry.FixedChart.diameters_pos (by omega) (B.mesh m)).1
  refine ⟨R,ht.2.1,F.mappedMesh_shape (B.shape m) j,
    lower_minimum hafill I.ratio_pos I.ratio_lt_one hμ hsize.1 (F.mappedMesh_minimum_lower j),
    cert,(F.mappedPositiveCertificate (B.faceToFace m) hd j).nonnegative,?_⟩
  exact (F.mappedCertificate_energy_generation (B.faceToFace m) hd j).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le hsize.2 _) hE0)
      (pow_nonneg hbeta.le _))

end RitzPk.AffineInterior
