import RitzPk.BallsV9Main
import RitzPk.Completion.Geometry.PersistentCommonInputLocality
import RitzPk.IntrinsicBankBuild
import RitzPk.IntrinsicWindows
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace RitzPk.AffineInterior
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open Completion.IntrinsicApproximation
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ ell : ℝ}

/-- A depth and an arbitrary physical host with affine intersecting cells.
The construction reuses the same seed and estimates as AffineInterior.build. -/
theorem supported_row (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (S : EnclosedSeed d k) (κ : ℝ) (hκ : 0 < κ)
    (Ω : TopologicalSpace.Opens (E d)) (hne : (Ω : Set (E d)).Nonempty) (ell : ℝ) :
    ∃ P : Constants Ω ell, ∃ (x : E d) (r : ℝ), 0 < r ∧ P.C.support = closedBall x r ∧ closedBall x r ⊆ (Ω : Set (E d)) ∧
      ∀ (M : MappedMesh Ω), M.FaceToFace → M.ShapeBound κ → ∀ i, CleanHost M (closedBall x r) i →
      ∀ j, ∃ Q : Row M k P j, Q.R.host = i ∧ tsupport (Q.cert.input : E d → ℝ) ⊆ interior (M.T i).cell ∧
        ∃ V : TopologicalSpace.Opens (E d), (V : Set (E d)) ⊆ (M.T i).cell ∧
          ∃ (hv : V ≤ Ω) (z : H01 V), (Q.cert.dual.val : H01 Ω) = H01_inclusion hv z := by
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
  refine ⟨P,x,r,hr,rfl,hball,?_⟩
  intro M hf hs i ht j
  have hD := Completion.Geometry.FixedChart.cell_diameter_pos (by omega) M i
  let F := Classical.choice (hfill M i ht.2.1 (hs i) hD)
  let R := F.intrinsicReplacement hd hf ht.2.2 j
  let Z := F.mappedCertificate hf hd j
  let cert : SignedStageCertificate (R.mesh.pkStage k) P.C.support (P.C.signal*P.C.growth^j) 1 := {
    input := Z.input
    support := Z.support.trans (fun _ hy => ht.1 (interior_subset hy))
    unit := Z.unit
    dual := Z.dual
    signal_bound := Z.signal_bound
    allProbe := Z.allProbe }
  have hsize := Completion.Geometry.FixedChart.cell_diameter_bounds M i
  have hμ := (Completion.Geometry.FixedChart.diameters_pos (by omega) M).1
  refine ⟨⟨R,ht.2.1,F.mappedMesh_shape hs j,
    lower_minimum hafill I.ratio_pos I.ratio_lt_one hμ hsize.1 (F.mappedMesh_minimum_lower j),
    cert,(F.mappedPositiveCertificate hf hd j).nonnegative,?_⟩,rfl,Z.support,?_⟩
  · exact (F.mappedCertificate_energy_generation hf hd j).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le hsize.2 _) hE0)
        (pow_nonneg hbeta.le _))
  · let z := affineCanonicalPlacedDual (I.input j) (F.convexCover j) F.placement F.scale_pos
    refine ⟨_,fun _ hy => interior_subset (F.placed_open_inside hy),
      F.placed_open_inside.trans (AvailableHost.hostOpen_inside M i),I.reaction⁻¹ • z.val,?_⟩
    rw [map_smul]
    rfl

end RitzPk.AffineInterior
