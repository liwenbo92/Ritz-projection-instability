import RitzPk.Completion.Geometry.SuppliedPlacedLocality
import RitzPk.Completion.Public.SuppliedLocalizedBank
import RitzPk.Completion.Public.SuppliedNormalizedConstruction

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.SuppliedLocalized
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open Geometry.SuppliedFamily Geometry.SuppliedNormalized
open scoped Classical ENNReal Distributions Topology

variable {d k q : ℕ} {Ω O : TopologicalSpace.Opens (E d)}

def InsertionBank.Locality {B : SuppliedMappedFamily Ω} {P : ControlledPolynomialSupply O B q}
    {H : HostSelection O B} {hd : 2 ≤ d}
    (A : InsertionBank B P H k hd) :=
  ∀ m (hm : A.onset ≤ m) n,
    Geometry.SuppliedNormalized.PlacedLocality (A.insert m hm n).certificate
      ⟨interior ((B.mesh m).T (H.host m)).cell, isOpen_interior⟩

theorem localizedInsertionBankWithLocality_of_enclosedSeed
    (S : EnclosedSeed d k) (hd : 2≤d) (hk : 1≤k)
    (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (H : HostSelection O B) : Nonempty (Σ A : InsertionBank B P H k hd, A.Locality) := by
  obtain ⟨I⟩ := S.canonicalInputs (by omega : 0<k) hd
  let seedBasis := canonicalReferenceBasis S
  have hQ := canonicalReference_domain S
  obtain ⟨Cref,Lhost,hCref,hLhost,hhosts⟩ := exists_original_normalized_hosts
    (by omega : 0<d) seedBasis S.geometry.outer (S.geometry.completedMesh 0) hQ
    P.L B.shape P.L_pos B.shape_pos
  obtain ⟨mref,E₀,ρ,Bnorm,Creact,κF,hmref,hE₀,hρ,hρ1,hBnorm,hCreact,hκF,
      hρeq,hBeq,hfill⟩ := uniform_positive_original_fillings S (by omega) I hd Lhost hLhost
  let κref : ℝ := Cref^2*κF
  have hκref : 0<κref := mul_pos (sq_pos_of_pos hCref) hκF
  let C : SuppliedNormalized.InsertionConstants := {
    alpha := min 1 (mref/(Cref*P.L))
    rho := ρ
    energy := E₀
    normBase := Bnorm
    signal := I.signal/4
    gamma := I.growth
    reaction := Creact
    shape := max B.shape (2*P.L^2*κref)
    alpha_pos := lt_min zero_lt_one (div_pos hmref (mul_pos hCref P.L_pos))
    alpha_le_one := min_le_left _ _
    rho_pos := hρ
    rho_lt_one := hρ1
    energy_pos := hE₀
    normBase_gt_one := hBnorm
    signal_pos := div_pos I.signal_pos (by norm_num)
    gamma_gt_one := I.growth_gt_one
    reaction_pos := hCreact
    shape_pos := B.shape_pos.trans_le (le_max_left _ _) }
  obtain ⟨onset,honset⟩ := eventually_atTop.mp (H.hostInCompact.and H.compactInStage)
  have make : ∀ m, onset ≤ m → ∀ n,
      Nonempty (Σ X : Insertion B P H k hd C κref m n,
        Geometry.SuppliedNormalized.PlacedLocality X.certificate
          ⟨interior ((B.mesh m).T (H.host m)).cell, isOpen_interior⟩) := by
    intro m hm n
    let R := realization B P m
    let host := H.host m
    have hh : 0<diam (R.mesh.T host).cell := Geometry.FixedChart.cell_diameter_pos (by omega) R.mesh host
    have hnormalized := (P.normalized m).2 host
    obtain ⟨outer,e,he,href,hmap,hphysical⟩ := hhosts (B.domain m) R host
      hnormalized (B.shapeBound m host).1 (B.shapeBound m host).2
    obtain ⟨F,hboundary,hFmin,hFshape,Z,hZE,hZR⟩ := hfill outer n
    let Nr := returnedReferenceMesh R host outer.host outer.reference_interior e href F
    have hNboundary := returnedReference_boundary R host outer.host outer.reference_interior seedBasis
      (outer_reference_hull outer seedBasis hQ) e href F hboundary
    obtain ⟨heLip,heiLip⟩ := affine_lipschitz_pair e hCref he
    letI : NeZero d := ⟨by omega⟩
    obtain ⟨hNmin,hNshape⟩ := Geometry.Host.lowShell_affineMesh_minimum_shape F
      (Geometry.Host.normalized_reference_nonempty outer.host outer.reference_interior)
      e hCref heLip heiLip hFshape
    let replacement := Geometry.FixedHost.oneHostReplacement R host Nr hd hNboundary
    let Zplaced := directPlacedCertificate R host outer F e href hd hmap hphysical hCreact.le Z hZR
    have hcell := SuppliedNormalized.outer_cell_return R host outer (by omega) hphysical
    have hsupport : tsupport (Zplaced.input:E d→ℝ)⊆H.compact := by
      intro x hx
      apply (honset m hm).1
      exact hcell ▸ Zplaced.support hx
    let Zfinal : SignedStageCertificate (replacement.mesh.pkStage k) H.compact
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
      P.L_pos hnormalized
    have hminRef : (mref*ρ^n)/Cref≤Nr.minDiameter :=
      (div_le_div_of_nonneg_right hFmin hCref.le).trans hNmin
    have hhostBudget : C.alpha*hostSize B H m*C.rho^n≤
        (diam (R.mesh.T host).cell/P.L)*Nr.minDiameter := by
      calc
        _≤(mref/(Cref*P.L))*hostSize B H m*ρ^n := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_right _ _) diam_nonneg) (pow_nonneg hρ.le n)
        _=(diam (R.mesh.T host).cell/P.L)*((mref*ρ^n)/Cref) := by
          dsimp only [hostSize,R,realization,host]
          field_simp [hCref.ne',P.L_pos.ne'] <;> ring
        _≤_ := mul_le_mul_of_nonneg_left hminRef (div_pos hh P.L_pos).le
    have hminimum : min (B.mesh m).minDiameter
        (C.alpha*hostSize B H m*C.rho^n)≤replacement.mesh.minDiameter :=
      (min_le_min_left _ hhostBudget).trans hminLocal
    have hshape : replacement.mesh.ShapeBound C.shape :=
      replacement_shape_local (by omega : 0<d) R host Nr P.L_pos hκref
        hnormalized (B.shapeBound m) hNshape
    have henergy : ‖H01_gradient (B.domain m) (H01_test (B.domain m) Zfinal.input)‖^2≤
        (hostSize B H m)^(d-2)*(C.energy*C.normBase^n)^2 := by
      have hexact := directPlacedCertificate_energy R host outer F e href hd hmap hphysical hCreact.le Z hZR
      change ‖H01_gradient (B.domain m) (H01_test (B.domain m) Zplaced.input)‖^2≤_
      rw [hexact]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hZE 2) (pow_nonneg diam_nonneg _)
    let X : Insertion B P H k hd C κref m n := {
      referenceFilling := Nr
      wholeBoundary := hNboundary
      referenceShape := hNshape
      replacement := replacement
      replacement_eq := rfl
      host_eq := rfl
      certificate := Zfinal
      positive := directPlacedCertificate_positive R host outer F e href hd hmap hphysical hCreact.le Z hZR
      shape := hshape
      minimum := hminimum
      energy := henergy }
    let W := directPlacedCertificate_interior R host outer F e href hd hmap hphysical hCreact.le Z hZR
    exact ⟨⟨X,W.repack Zfinal rfl rfl⟩⟩
  let A : InsertionBank B P H k hd := {
    constants := C,referenceShape := κref,referenceShape_pos := hκref,onset := onset,
    supportInside := fun m hm => (honset m hm).2,
    hostInside := fun m hm => (honset m hm).1,insert := fun m hm n => (Classical.choice (make m hm n)).1 }
  exact ⟨⟨A, fun m hm n => (Classical.choice (make m hm n)).2⟩⟩

theorem localizedInsertionBank_of_enclosedSeed
    (S : EnclosedSeed d k) (hd : 2≤d) (hk : 1≤k)
    (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (H : HostSelection O B) : Nonempty (InsertionBank B P H k hd) := by
  obtain ⟨⟨A,_⟩⟩ := localizedInsertionBankWithLocality_of_enclosedSeed S hd hk B P H
  exact ⟨A⟩

theorem localizedInsertionBankWithLocality_exists (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (H : HostSelection O B) : Nonempty (Σ A : InsertionBank B P H k hd, A.Locality) := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  exact localizedInsertionBankWithLocality_of_enclosedSeed S hd hk B P H

theorem localizedInsertionBank_exists (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (B : SuppliedMappedFamily Ω) (P : ControlledPolynomialSupply O B q)
    (H : HostSelection O B) : Nonempty (InsertionBank B P H k hd) := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  exact localizedInsertionBank_of_enclosedSeed S hd hk B P H

end RitzPk.Completion.Public.SuppliedLocalized
