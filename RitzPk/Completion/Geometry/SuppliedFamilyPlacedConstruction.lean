import RitzPk.Completion.Geometry.SuppliedFamilyPlacedNormalized
import RitzPk.Completion.Geometry.SuppliedFamilyTransitionCertificate
import RitzPk.Completion.Geometry.SuppliedFamilyReplacementBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SuppliedFamily
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical ENNReal

variable {d k : ℕ}

theorem transition_minimum_power {a δ m ρ : ℝ}
    (ha : 0≤a) (hδ : 0≤δ) (hm : 0≤m) (hρ : 0≤ρ) (hρ1 : ρ≤1)
    (J : ℕ) {u v : ℝ} (hu : m*ρ^J≤u) (hv : min (δ*u) a≤v) :
    min (δ*m) a*ρ^J≤v := by
  have hp : 0≤ρ^J := pow_nonneg hρ J
  have hp1 : ρ^J≤1 := pow_le_one₀ hρ hρ1
  apply le_trans _ hv
  apply le_min
  · calc
      _≤(δ*m)*ρ^J := mul_le_mul_of_nonneg_right (min_le_left _ _) hp
      _=δ*(m*ρ^J) := by ring
      _≤δ*u := mul_le_mul_of_nonneg_left hu hδ
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hp1 ha)

set_option maxHeartbeats 1200000 in
/-- Fixed reference and analytic constants precede every actual physical
host. The certificate is constructed on precisely FixedHost.mesh R host N.
No output mesh, reaction bound, final grading or final minimum is assumed. -/
theorem uniform_placed_canonical_certificates
    (S : EnclosedSeed d k) (hk : 0<k) (I : S.CanonicalInputs hk)
    (hd : 2≤d) (Lhost : ℝ) (hLhost : 1≤Lhost) :
    ∃ A ρ E₀ Benergy C κref : ℝ,
      0<A ∧ 0<ρ ∧ ρ<1 ∧ 0<E₀ ∧ 1<Benergy ∧ 0<C ∧ 0<κref ∧
      ρ=I.ratio^(6*I.slope)/I.growth ∧
      Benergy=I.growth/I.ratio^(2*I.slope) ∧
      ∀ (Ω : TopologicalSpace.Opens (E d)) (R : FixedRealization Ω)
        (host : Fin R.mesh.n)
        (H : SignedHostClass S.geometry.outer (S.geometry.completedMesh 0) Lhost)
        (center : E d),
        H.host.chart=normalizedCell (R.mesh.T host) (canonicalReferenceBasis S) center
          (diam (R.mesh.T host).cell) (FixedChart.cell_diameter_pos (by omega) R.mesh host) →
        similarityMap (LinearIsometryEquiv.refl ℝ (E d)) center
          (diam (R.mesh.T host).cell) '' (H.host.U:Set (E d))=interior (R.mesh.T host).cell →
        ∀ J : ℕ, ∃ N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host),
          simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host)≤N.complex ∧
          A*ρ^J≤N.minDiameter ∧ N.ShapeBound κref ∧
          ∃ Z : SignedStageCertificate ((FixedHost.mesh R host N).pkStage k)
              (R.mesh.T host).cell ((I.signal*I.growth^J)/2) C,
            ‖H01_gradient Ω (H01_test Ω Z.input)‖^2≤
              (diam (R.mesh.T host).cell)^(d-2)*(E₀*Benergy^J)^2 ∧
            ∀ v : FreeMappedProbe (FixedHost.mesh R host N) (fun _=>k),
              freeMappedSup v≠⊤ →
                |freeMappedPair v (Z.dual.val:H01 Ω)|≤C*(freeMappedSup v).toReal := by
  let q := canonicalReferenceBasis S
  have hQ := canonicalReference_domain S
  obtain ⟨p,hp⟩ := affineBasisHull_interior_nonempty q
  have hpQ : p∈(S.geometry.outer:Set (E d)) := hQ.symm ▸ hp
  let δ : ℝ := 1/2
  have hδ : 0<δ := by norm_num [δ]
  have hδ1 : δ<1 := by norm_num [δ]
  obtain ⟨Cref,hCref,hchange⟩ := referenceChange_bounds (by omega : 0<d) q
  obtain ⟨a,κC,ha,hκC,htransition⟩ := uniform_unsplit_transition_certificates
    (by omega) S.geometry.outer q (S.geometry.completedMesh 0) hQ p hpQ δ hδ hδ1
  obtain ⟨c,C,κR,κP,m,E₀,ρ,Benergy,hc,hC,hκR,hκP,hm,hE₀,hρ,hρ1,hB,hρeq,hBeq,hhost⟩ :=
    uniform_contracted_canonical_host_bases S hk I hd Lhost hLhost p hpQ δ hδ hδ1
  let A : ℝ := min (δ*m) a/Cref
  let κref : ℝ := Cref^2*max κR κC
  have hA : 0<A := div_pos (lt_min (mul_pos hδ hm) ha) hCref
  have hκref : 0<κref := mul_pos (sq_pos_of_pos hCref) (hκR.trans_le (le_max_left _ _))
  refine ⟨A,ρ,E₀,Benergy,C,κref,hA,hρ,hρ1,hE₀,hB,hC,hκref,hρeq,hBeq,?_⟩
  intro Ω R host H center hchart hphysical J
  obtain ⟨P,hPmin,hPenergy⟩ := hhost H J
  obtain ⟨F,hboundary,hFmin,hFshape,hMshape,Z,hZinput,hZdual,hZenergy,hZreact⟩ :=
    htransition Lhost H k _ _ c C κR κP hC.le P
  let N := actualReturnedMesh hd R host q H center hchart F
  have hNboundary := actualReturnedMesh_boundary hd R host q hQ H center hchart F hboundary
  obtain ⟨hNmin,hNshape⟩ := actualReturnedMesh_bounds hd R host q H center hchart
    F hCref hchange hFshape
  have hNpower : A*ρ^J≤N.minDiameter := by
    have hFpower := transition_minimum_power ha.le hδ.le hm.le hρ.le hρ1.le J hPmin hFmin
    calc
      _=(min (δ*m) a*ρ^J)/Cref := by dsimp only [A]; ring
      _≤F.minDiameter/Cref := div_le_div_of_nonneg_right hFpower hCref.le
      _≤N.minDiameter := hNmin
  let Zplaced := normalizedPlacedCertificate hd R host q H center hchart hphysical
    F k hC.le Z hZreact
  have hlocalEnergy : ‖H01_gradient H.host.U (H01_test H.host.U Z.input)‖≤E₀*Benergy^J := by
    rw [hZinput,affineExtendTest_gradient]
    exact hPenergy
  have henergy : ‖H01_gradient Ω (H01_test Ω Zplaced.input)‖^2≤
      (diam (R.mesh.T host).cell)^(d-2)*(E₀*Benergy^J)^2 := by
    have hexact := actualPlacedCertificate_energy R host H.host
      (signedHost_referenceInterior H) H.physicalInterior (signedHost_forwardInterior H)
      F (referenceChange q) (actual_reference_return hd R host q H center hchart)
      center (FixedChart.cell_diameter_pos (by omega) R.mesh host)
      (actual_forward_return hd R host q H center hchart) hphysical
      (actual_original_interior hd R host q H center hchart hphysical) hd k hC.le Z hZreact
    change ‖H01_gradient Ω (H01_test Ω Zplaced.input)‖^2=_ at hexact
    rw [hexact]
    exact mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (norm_nonneg _) (mul_pos hE₀ (pow_pos (zero_lt_one.trans hB) J)).le).mpr
        hlocalEnergy) (pow_nonneg diam_nonneg _)
  have hsupport : tsupport (Zplaced.input:E d→ℝ)⊆(R.mesh.T host).cell := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Zplaced.support hx
    have hyU := contractedSignedHost_compact_inside H p hpQ δ hδ hδ1 hy
    exact interior_subset (hphysical ▸ Set.mem_image_of_mem _ hyU)
  let Zfinal : SignedStageCertificate ((FixedHost.mesh R host N).pkStage k)
      (R.mesh.T host).cell ((I.signal*I.growth^J)/2) C :=
    { input := Zplaced.input
      support := hsupport
      unit := Zplaced.unit
      dual := Zplaced.dual
      signal_bound := Zplaced.signal_bound
      allProbe := Zplaced.allProbe }
  refine ⟨N,hNboundary,hNpower,hNshape,Zfinal,henergy,?_⟩
  exact SuppliedSimilarity.placedCertificate_freeReaction hd center
    (FixedChart.cell_diameter_pos (by omega) R.mesh host)
    (placedHost_inside R host H.host center
      (FixedChart.cell_diameter_pos (by omega) R.mesh host) hphysical)
    (Host.subdivisionMesh H.host F (signedHost_referenceInterior H)
      H.physicalInterior (signedHost_forwardInterior H)) (FixedHost.mesh R host N)
    (placedCoreIndex R host H.host (signedHost_referenceInterior H) H.physicalInterior
      (signedHost_forwardInterior H) F (referenceChange q)
      (actual_reference_return hd R host q H center hchart)) (fun _=>referenceChange q)
    (placedCore_reference R host H.host (signedHost_referenceInterior H) H.physicalInterior
      (signedHost_forwardInterior H) F (referenceChange q)
      (actual_reference_return hd R host q H center hchart))
    (placedCore_forward R host H.host (signedHost_referenceInterior H) H.physicalInterior
      (signedHost_forwardInterior H) F (referenceChange q)
      (actual_reference_return hd R host q H center hchart) center
      (actual_forward_return hd R host q H center hchart))
    (placedCore_or_exterior R host H.host (signedHost_referenceInterior H) H.physicalInterior
      (signedHost_forwardInterior H) F (referenceChange q)
      (actual_reference_return hd R host q H center hchart) center
      (FixedChart.cell_diameter_pos (by omega) R.mesh host) hphysical
      (actual_original_interior hd R host q H center hchart hphysical))
    k hC.le Z hZreact

end RitzPk.Completion.Geometry.SuppliedFamily
