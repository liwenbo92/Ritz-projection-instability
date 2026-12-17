import RitzPk.Completion.Geometry.SuppliedPlacedLocality
import RitzPk.Completion.Core.AllDegree
import RitzPk.Completion.Public.SuppliedNormalizedBank
import RitzPk.Completion.Geometry.SuppliedNormalizedPlacement

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedNormalized
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open Geometry.SuppliedFamily Geometry.SuppliedNormalized
open scoped Classical ENNReal Distributions Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def suppliedRealization (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B)
    (m : ℕ) : FixedRealization (B.domain m) where
  mesh := B.mesh m
  faceToFace := B.faceToFace m
  compatible := (N.compatible m).1
  boundaryFitted := (N.compatible m).2
  chartBound i := Classical.choose (B.individuallyBiLipschitz m i)
  chartBiLipschitz i := Classical.choose_spec (B.individuallyBiLipschitz m i)

theorem outer_cell_return (R : FixedRealization Ω) (host : Fin R.mesh.n)
    {Q : TopologicalSpace.Opens (E d)} {B : BoundaryFittedMesh Q} {L : ℝ}
    (H : OuterHostClass Q B L) (hd : 0<d)
    (hphysical : SuppliedSimilarity.map 0 (diam (R.mesh.T host).cell) ''
      (H.host.U:Set (E d))=interior (R.mesh.T host).cell) :
    SuppliedSimilarity.map 0 (diam (R.mesh.T host).cell) '' H.host.chart.cell=
      (R.mesh.T host).cell := by
  have hh := Geometry.FixedChart.cell_diameter_pos hd R.mesh host
  rw [H.host.physEq]
  exact ((SuppliedSimilarity.homeomorph 0 hh).image_closure (H.host.U : Set (E d))).trans
    ((congrArg closure hphysical).trans (original_cell_regular R host))

def InsertionBank.Locality {B : SuppliedMappedFamily Ω} {N : NormalizedSupply B} {hd : 2 ≤ d}
    (A : InsertionBank B N k hd) :=
  ∀ m (hm : A.onset ≤ m) n,
    Geometry.SuppliedNormalized.PlacedLocality (A.insert m hm n).certificate
      ⟨interior ((B.mesh m).T (N.host m)).cell, isOpen_interior⟩

/-- Concrete source and mesh construction. The bank's returned record
is proved here, not required from the caller of an original endpoint. -/
theorem normalizedInsertionBankWithLocality_of_enclosedSeed
    (S : EnclosedSeed d k) (hd : 2≤d) (hk : 1≤k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B) :
    Nonempty (Σ A : InsertionBank B N k hd, A.Locality) := by
  obtain ⟨I⟩ := S.canonicalInputs (by omega : 0<k) hd
  let q := canonicalReferenceBasis S
  have hQ := canonicalReference_domain S
  obtain ⟨Cref,Lhost,hCref,hLhost,hhosts⟩ := exists_original_normalized_hosts
    (by omega : 0<d) q S.geometry.outer (S.geometry.completedMesh 0) hQ
    N.L B.shape N.L_pos B.shape_pos
  obtain ⟨mref,E₀,ρ,Bnorm,Creact,κF,hmref,hE₀,hρ,hρ1,hBnorm,hCreact,hκF,
      hρeq,hBeq,hfill⟩ := uniform_positive_original_fillings S (by omega) I hd Lhost hLhost
  let κref : ℝ := Cref^2*κF
  have hκref : 0<κref := mul_pos (sq_pos_of_pos hCref) hκF
  let C : InsertionConstants := {
    alpha := min 1 (mref/(Cref*N.L))
    rho := ρ
    energy := E₀
    normBase := Bnorm
    signal := I.signal/4
    gamma := I.growth
    reaction := Creact
    shape := max B.shape (2*N.L^2*κref)
    alpha_pos := lt_min zero_lt_one (div_pos hmref (mul_pos hCref N.L_pos))
    alpha_le_one := min_le_left _ _
    rho_pos := hρ
    rho_lt_one := hρ1
    energy_pos := hE₀
    normBase_gt_one := hBnorm
    signal_pos := div_pos I.signal_pos (by norm_num)
    gamma_gt_one := I.growth_gt_one
    reaction_pos := hCreact
    shape_pos := B.shape_pos.trans_le (le_max_left _ _) }
  obtain ⟨onset,honset⟩ := eventually_atTop.mp
    (N.hostInCompact.and (N.compactExhaustion N.compact N.compactness N.interior))
  have make : ∀ m, onset ≤ m → ∀ n,
      Nonempty (Σ X : Insertion B N k C m n,
        Geometry.SuppliedNormalized.PlacedLocality X.certificate
          ⟨interior ((B.mesh m).T (N.host m)).cell, isOpen_interior⟩) := by
    intro m hm n
    let R := suppliedRealization B N m
    let host := N.host m
    have hh : 0<diam (R.mesh.T host).cell := Geometry.FixedChart.cell_diameter_pos (by omega) R.mesh host
    obtain ⟨H,e,he,href,hmap,hphysical⟩ := hhosts (B.domain m) R host
      (N.normalized m) (B.shapeBound m host).1 (B.shapeBound m host).2
    obtain ⟨F,hboundary,hFmin,hFshape,Z,hZE,hZR⟩ := hfill H n
    let Nr := returnedReferenceMesh R host H.host H.reference_interior e href F
    have hNboundary := returnedReference_boundary R host H.host H.reference_interior q
      (outer_reference_hull H q hQ) e href F hboundary
    obtain ⟨heLip,heiLip⟩ := affine_lipschitz_pair e hCref he
    letI : NeZero d := ⟨by omega⟩
    obtain ⟨hNmin,hNshape⟩ := Geometry.Host.lowShell_affineMesh_minimum_shape F
      (Geometry.Host.normalized_reference_nonempty H.host H.reference_interior)
      e hCref heLip heiLip hFshape
    let replacement := Geometry.FixedHost.oneHostReplacement R host Nr hd hNboundary
    let Zplaced := directPlacedCertificate R host H F e href hd hmap hphysical hCreact.le Z hZR
    have hcell := outer_cell_return R host H (by omega) hphysical
    have hsupport : tsupport (Zplaced.input:E d→ℝ)⊆N.compact := by
      intro x hx
      apply (honset m hm).1
      exact hcell ▸ Zplaced.support hx
    let Zfinal : SignedStageCertificate (replacement.mesh.pkStage k) N.compact
        (C.signal*C.gamma^n) C.reaction := {
      input := Zplaced.input
      support := hsupport
      unit := Zplaced.unit
      dual := Zplaced.dual
      signal_bound := by
        have hb := Zplaced.signal_bound
        convert! hb using 1 <;> simp only [C] <;> ring
      allProbe := Zplaced.allProbe }
    have hminLocal := replacement_minimum_local (by omega : 0<d) R host Nr
      N.L_pos (N.normalized m)
    have hminRef : (mref*ρ^n)/Cref≤Nr.minDiameter :=
      (div_le_div_of_nonneg_right hFmin hCref.le).trans hNmin
    have hhostBudget : C.alpha*hostSize B N m*C.rho^n≤
        (diam (R.mesh.T host).cell/N.L)*Nr.minDiameter := by
      calc
        _≤(mref/(Cref*N.L))*hostSize B N m*ρ^n := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right _ _) diam_nonneg) (pow_nonneg hρ.le n)
        _=(diam (R.mesh.T host).cell/N.L)*((mref*ρ^n)/Cref) := by
          dsimp only [hostSize,R,suppliedRealization,host]
          field_simp [hCref.ne',N.L_pos.ne'] <;> ring
        _≤_ := mul_le_mul_of_nonneg_left hminRef (div_pos hh N.L_pos).le
    have hminimum : min (B.mesh m).minDiameter
        (C.alpha*hostSize B N m*C.rho^n)≤replacement.mesh.minDiameter :=
      (min_le_min_left _ hhostBudget).trans hminLocal
    have hshape : replacement.mesh.ShapeBound C.shape :=
      replacement_shape_local (by omega : 0<d) R host Nr N.L_pos hκref
        (N.normalized m) (B.shapeBound m) hNshape
    have henergy : ‖H01_gradient (B.domain m) (H01_test (B.domain m) Zfinal.input)‖^2≤
        (hostSize B N m)^(d-2)*(C.energy*C.normBase^n)^2 := by
      have hexact := directPlacedCertificate_energy R host H F e href hd hmap hphysical hCreact.le Z hZR
      change ‖H01_gradient (B.domain m) (H01_test (B.domain m) Zplaced.input)‖^2≤_
      rw [hexact]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hZE 2) (pow_nonneg diam_nonneg _)
    let X : Insertion B N k C m n := {
      replacement := replacement
      host_eq := rfl
      certificate := Zfinal
      positive := directPlacedCertificate_positive R host H F e href hd hmap hphysical hCreact.le Z hZR
      shape := hshape
      minimum := hminimum
      energy := henergy }
    let W := directPlacedCertificate_interior R host H F e href hd hmap hphysical hCreact.le Z hZR
    exact ⟨⟨X,W.repack Zfinal rfl rfl⟩⟩
  let A : InsertionBank B N k hd := {
    constants := C,onset := onset,
    supportInside := fun m hm => (honset m hm).2,insert := fun m hm n => (Classical.choice (make m hm n)).1 }
  exact ⟨⟨A, fun m hm n => (Classical.choice (make m hm n)).2⟩⟩

theorem normalizedInsertionBank_of_enclosedSeed
    (S : EnclosedSeed d k) (hd : 2≤d) (hk : 1≤k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B) :
    Nonempty (InsertionBank B N k hd) := by
  obtain ⟨⟨A,_⟩⟩ := normalizedInsertionBankWithLocality_of_enclosedSeed S hd hk B N
  exact ⟨A⟩

theorem normalizedInsertionBankWithLocality_exists (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B) :
    Nonempty (Σ A : InsertionBank B N k hd, A.Locality) := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  exact normalizedInsertionBankWithLocality_of_enclosedSeed S hd hk B N

theorem normalizedInsertionBank_exists (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (B : SuppliedMappedFamily Ω) (N : NormalizedSupply B) :
    Nonempty (InsertionBank B N k hd) := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  exact normalizedInsertionBank_of_enclosedSeed S hd hk B N

end RitzPk.Completion.Public.SuppliedNormalized
