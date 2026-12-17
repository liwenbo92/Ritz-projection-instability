import RitzPk.IntrinsicBankBuild
import RitzPk.AvailableRateEnergy
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.AffineInterior
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.AvailableScales
open scoped Classical ENNReal Distributions Topology
variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {κ ell : ℝ}

def AtHost {B : AffineInteriorFamily Ω κ} {P : Constants Ω ell}
    (F : Bank B k P) : Prop :=
  ∀ m (hm : F.onset ≤ m) j,
    let Y := F.replace m hm j
    let s := diam ((B.mesh m).T Y.R.host).cell
    min (B.mesh m).minDiameter (P.a*s*P.τ^j) ≤ Y.R.mesh.minDiameter ∧
    ‖H01_gradient Ω (H01_test Ω Y.cert.input)‖^2 ≤ P.E₀*s^(d-2)*P.β^j

theorem affine_sharp (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (S : EnclosedSeed d k) (κ : ℝ) (hκ : 0 < κ)
    (Ω : TopologicalSpace.Opens (E d)) (hne : (Ω : Set (E d)).Nonempty) (ell : ℝ) :
    ∃ (I : S.CanonicalInputs hk) (P : Constants Ω ell),
      S.SourceRate hk I ∧ P.τ = I.ratio^(2*I.slope) ∧
      P.β = (max 1 (S.geometry.copiedNormBase S.frozen.β))^2 ∧
      ∀ B : AffineInteriorFamily Ω κ, ∃ F : Bank B k P, AtHost F := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+1 := ⟨d-1,by omega⟩
  have hkp : 0<k := by omega
  obtain ⟨I,hI⟩ := S.canonicalInputs_with_rate_of_two_le hkp hd
  obtain ⟨L,hL,hinput⟩ := hI.energy
  obtain ⟨center,rho,hrho,afill,bfill,kfill,Nfill,hcenter,hafill,hbfill,hkfill,hfill⟩ :=
    S.availableHostFillings hkp I κ hκ
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
  let E0 : ℝ := rho^((n+1)-2)*L^2
  let beta : ℝ := S.geometry.copiedEnergyBase S.frozen.β
  have hE0 : 0 ≤ E0 := mul_nonneg (pow_nonneg hrho.le _) (sq_nonneg _)
  have hone : 1 < beta := lt_trans (one_lt_pow₀ I.growth_gt_one (by decide : 2 ≠ 0)) hI.growth_energy
  have hbeta := zero_lt_one.trans hone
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
  refine ⟨I,P,hI,rfl,?_,?_⟩
  · have hge : 1 ≤ S.geometry.copiedNormBase S.frozen.β :=
      Real.one_le_sqrt.mpr hone.le
    rw [max_eq_right hge,S.geometry.copiedNormBase_sq]
  intro B
  obtain ⟨N,host,hhost⟩ := IntrinsicHost.fixed_ball_hosts B x r hr hball
  suffices h : ∀ m, N ≤ m → ∀ j, ∃ Y : Row (B.mesh m) k P j,
      let s := diam ((B.mesh m).T Y.R.host).cell
      min (B.mesh m).minDiameter (P.a*s*P.τ^j) ≤ Y.R.mesh.minDiameter ∧
      ‖H01_gradient Ω (H01_test Ω Y.cert.input)‖^2 ≤ P.E₀*s^((n+1)-2)*P.β^j by
    choose Y hY using h
    exact ⟨⟨N,Y⟩,hY⟩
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
  have he := F.mappedCertificate_rate (B.faceToFace m) hd j L (hinput j)
  refine ⟨⟨R,ht.2.1,F.mappedMesh_shape (B.shape m) j,
    lower_minimum hafill I.ratio_pos I.ratio_lt_one hμ hsize.1 (F.mappedMesh_minimum_lower j),
    cert,(F.mappedPositiveCertificate (B.faceToFace m) hd j).nonnegative,?_⟩,?_,he⟩
  · exact he.trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD.le hsize.2 _) hE0)
        (pow_nonneg hbeta.le _))
  · apply le_trans _ (F.mappedMesh_minimum_lower j)
    apply min_le_min le_rfl
    change min 1 (afill * I.ratio ^ (2*I.intercept)) * diam ((B.mesh m).T (host m)).cell *
      (I.ratio ^ (2*I.slope))^j ≤ _
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hD.le)
      (pow_nonneg (pow_nonneg I.ratio_pos.le _) _)).trans
    rw [Nat.mul_add,pow_add,← Nat.mul_assoc, pow_mul I.ratio (2*I.slope)]
    exact le_of_eq (by ring)

end RitzPk.AffineInterior
