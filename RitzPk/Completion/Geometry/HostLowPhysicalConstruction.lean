import RitzPk.Completion.Geometry.HostLowCanonicalIntegration
import RitzPk.Completion.Geometry.HostCanonicalPhysicalPairing
import RitzPk.Completion.Geometry.HostInsertedEnergy
import RitzPk.Completion.Geometry.HostSmoothUnit
import RitzPk.Completion.Geometry.HostHighCutoffs
import RitzPk.Completion.Geometry.HostDifferenceNormalization

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped Classical NNReal ENNReal Distributions Topology

variable {d : ℕ}

/-- Both actual H01 fields vanish away from the support of their
genuine compact Lipschitz representative. No boundary-trace substitute
for compact support is used. -/
theorem H01_compactRepresentative_supported {Ω : TopologicalSpace.Opens (E d)}
    (u : H01 Ω) {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hs : HasCompactSupport f)
    (hvalue : (H01_value Ω u : E d → ℝ) =ᵐ[volume] f)
    {S : Set (E d)} (hsupport : tsupport f⊆S) :
    ∀ᵐ x ∂volume, x∉S → H01_value Ω u x=0 ∧ H01_gradient Ω u x=0 := by
  have hgradient := H01_gradient_eq_compactRepresentative u hf hs hvalue
  filter_upwards [hvalue,hgradient] with x hx hg hnot
  have hn : x∉tsupport f := fun h => hnot (hsupport h)
  rw [hx,hg]
  refine ⟨image_eq_zero_of_notMem_tsupport hn,?_⟩
  simp only [gradient,fderiv_of_notMem_tsupport ℝ hn,map_zero]

/-- The raw low moment produces the same physical dual and a smooth
unit source with the original signed signal and energy scales. All
constants precede the host, centre, radius, canonical input, h and s.
The full canonical free reaction is retained for the later actual
physical-probe bridge; it is not itself called a physical reaction. -/
theorem exists_lowPhysical_analytic (hd : 2≤d) (k : ℕ) (hk : 1≤k)
    (Q : TopologicalSpace.Opens (E d)) (hQ : IsCompact (closure (Q : Set (E d))))
    (L R RQ C₀ s₀ Cm Cz Cw Cr κ : ℝ)
    (hL : 1≤L) (hR : 0<R) (hRQ : 0<RQ) (hC₀ : 0<C₀)
    (hs₀ : 0<s₀) (hCm : 0<Cm) (hCz : 0≤Cz) (hCw : 0≤Cw)
    (hCr : 0<Cr) (hκ : 0<κ)
    (hQball : closure (Q : Set (E d))⊆ball (0:E d) RQ)
    (hlarge : L^2*RQ≤C₀) (hC₀R : R≤C₀) :
    ∃ ε δ Creact Csource : ℝ, 0<ε ∧ 0<δ ∧ 0<Creact ∧ 0<Csource ∧
      ∀ (T : MappedCell d) (hT : ClosedCellBiLipschitz T L),
      Convex ℝ T.refCell →
      MapsTo T.forward (interior T.refCell) (interior T.cell) →
      MapsTo T.inverse (interior T.cell) (interior T.refCell) →
      ∀ center : E d, ball center (4*R)⊆interior T.cell →
      ∀ (r : ℝ) (hr : 0<r), r≤R/4 →
      ∀ (h s : ℝ) (I : CanonicalHostInput Q k h s s₀ Cm Cz Cw Cr κ),
      rawInverseOscillation T center R r≤(ε*h)^2 →
      ∀ (Ω : TopologicalSpace.Opens (E d)), interior T.cell⊆(Ω : Set (E d)) →
      ∃ x∈ball center R, ∃ A : E d ≃L[ℝ] E d,
        T.inverse x∈interior T.refCell ∧ T.forward (T.inverse x)=x ∧
        HasFDerivAt T.forward A.toContinuousLinearMap (T.inverse x) ∧
        HasFDerivAt T.inverse A.symm.toContinuousLinearMap x ∧
        ‖A.toContinuousLinearMap‖≤L ∧ ‖A.symm.toContinuousLinearMap‖≤L ∧
        closedBall (T.inverse x) (R/L)⊆interior T.refCell ∧
        lowAffineInsertion (T.inverse x) A (r/C₀) (div_pos hr hC₀) ''
          closure (Q : Set (E d))⊆interior T.refCell ∧
        T.forward '' (lowAffineInsertion (T.inverse x) A (r/C₀) (div_pos hr hC₀) ''
          closure (Q : Set (E d)))⊆ball x r ∧
        ∃ (CzLip : ℝ≥0) (g : E d → ℝ)
          (p : matchedLocalPk (fun _ : simplicialTopCells I.mesh.complex => k)
            (simplicialTopCellHull I.mesh.complex)),
          LipschitzWith CzLip g ∧ HasCompactSupport g ∧ tsupport g⊆closure (Q : Set (E d)) ∧
          (H01_value Q (I.z : H01 Q) : E d → ℝ) =ᵐ[volume] g ∧
          (H01_gradient Q (I.z : H01 Q) : E d → E d) =ᵐ[volume] gradient g ∧
          (∀ i, EqOn g (p.val i).val (simplicialTopCellHull I.mesh.complex i)) ∧
          ∃ (Z : H01 Ω) (w : TestFunction Ω ℝ ⊤),
            (H01_value Ω Z : E d → ℝ) =ᵐ[volume]
              (fun y => ((r/C₀)^(d-2))⁻¹*compactChartPush T
                (affineCompactPull (T.inverse x) A (r/C₀) (div_pos hr hC₀) g) y) ∧
            (H01_gradient Ω Z : E d → E d) =ᵐ[volume.restrict (interior T.cell)]
              (fun y => ((r/C₀)^(d-2))⁻¹ • ((r/C₀)⁻¹ • (fderiv ℝ T.inverse y).adjoint
                (A.toContinuousLinearMap.adjoint
                  (gradient g ((lowAffineInsertion (T.inverse x) A (r/C₀)
                    (div_pos hr hC₀)).symm (T.inverse y)))))) ∧
            (∀ᵐ y ∂volume, y∉ball x r → H01_value Ω Z y=0 ∧ H01_gradient Ω Z y=0) ∧
            tsupport (w : E d → ℝ)⊆ball center (4*R) ∧
            (∀ y, |w y|≤1) ∧
            eLpNorm (w : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d)))=1 ∧
            s/2≤H01_dirichlet Ω (H01_test Ω w) Z ∧
            ‖H01_gradient Ω (H01_test Ω w)‖≤Csource*s/h ∧
            ∃ hB : MemLp (fun ξ => lowMetricField T (T.inverse x) A (r/C₀)
                (div_pos hr hC₀) ξ-ContinuousLinearMap.id ℝ (E d)) 2
                (volume.restrict (Q : Set (E d))),
              ‖hB.toLp (fun ξ => lowMetricField T (T.inverse x) A (r/C₀)
                (div_pos hr hC₀) ξ-ContinuousLinearMap.id ℝ (E d))‖≤δ*h ∧
              ∀ (q : matchedLocalPk (fun _ : simplicialTopCells I.mesh.complex => k)
                  (simplicialTopCellHull I.mesh.complex)) (M : ℝ), 0≤M →
                (∀ i ξ, ξ∈simplicialTopCellHull I.mesh.complex i → |(q.val i).val ξ|≤M) →
                IntegrableOn (fun ξ => inner ℝ
                  (lowMetricField T (T.inverse x) A (r/C₀) (div_pos hr hC₀) ξ
                    (canonicalCellGradient I.mesh q ξ)) (H01_gradient Q I.z ξ))
                    (Q : Set (E d)) volume ∧
                |∫ ξ in (Q : Set (E d)), inner ℝ
                  (lowMetricField T (T.inverse x) A (r/C₀) (div_pos hr hC₀) ξ
                    (canonicalCellGradient I.mesh q ξ)) (H01_gradient Q I.z ξ)|≤Creact*M := by
  obtain ⟨ε,δ,Creact,hε,hδ,hCreact,hlow⟩ := exists_canonical_lowMetric_data k hk Q hQ
    L R RQ C₀ s₀ Cm Cz Cw Cr κ hL hR hRQ hC₀ hs₀ hCm hCz hCw hCr hκ hQball hlarge
  have hQb : Bornology.IsBounded (Q : Set (E d)) := hQ.isBounded.subset subset_closure
  obtain ⟨Ce,hCe,henergy⟩ := exists_inserted_canonical_source_energy hd Q hQb L Cw hL hCw
  let b₀ := highOriginUnitBump (show 0<d by omega) R hR
  let Cb : ℝ := ‖H01_gradient (highOriginDomain R) (H01_test _ b₀)‖
  let Csource : ℝ := (Ce+1+Cb)/s₀
  have hCb : 0≤Cb := norm_nonneg _
  have hCsource : 0<Csource := by dsimp only [Csource]; positivity
  refine ⟨ε,δ,Creact,Csource,hε,hδ,hCreact,hCsource,?_⟩
  intro T hT hConvex hF hG center hB4 r hr hrR h s I hmoment Ω hΩ
  obtain ⟨x,hx,A,hp,hFx,hDF,hDG,hA,hAi,hclear,hpatch,hphysical,hB,herror,hsi,hsignal,hreaction⟩ :=
    hlow T hT hF hG center hB4 r hr hrR h s I hmoment
  let σ : ℝ := r/C₀
  have hσ : 0<σ := div_pos hr hC₀
  have hσ1 : σ≤1 := (div_le_one hC₀).mpr (hrR.trans (by linarith))
  obtain ⟨CzLip,g,p,hg,hgs,hgin,hvalue,hgradient,hmatch,
      W₀,Z,hWvalue,hZvalue,hWgradient,hZgradient,hpairIntegral,hpair,hcap⟩ :=
    exists_inserted_canonical_pairing hd I T hL hT hConvex hF (T.inverse x) A hA hAi
      σ hσ hpatch Ω hΩ
  obtain ⟨CwLip,hw⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    I.w.hasCompactSupport I.w.contDiff (by simp)
  have hwin : tsupport (I.w : E d → ℝ)⊆closure (Q : Set (E d)) :=
    I.w.tsupport_subset.trans subset_closure
  let f := compactChartPush T (affineCompactPull (T.inverse x) A σ hσ I.w)
  have hrefw := affineCompactPull_inside T (T.inverse x) A σ hσ hpatch hwin
  have hrefg := affineCompactPull_inside T (T.inverse x) A σ hσ hpatch hgin
  have hwAff := affineCompactPull_lipschitz (T.inverse x) A σ hσ hw
  have hwCompact := affineCompactPull_compact (T.inverse x) A σ hσ I.w.hasCompactSupport
  have hf := compactChartPush_lipschitz T hT hF hwAff hrefw
  have hfs := compactChartPush_compact T hwCompact hrefw
  have hfSupport : tsupport f⊆ball x r := by
    exact ((compactChartPush_support T hwCompact hrefw).trans
      (image_mono ((affineCompactPull_support (T.inverse x) A σ hσ I.w).trans
        (image_mono hwin)))).trans hphysical
  have hgSupport : tsupport (compactChartPush T (affineCompactPull (T.inverse x) A σ hσ g))⊆
      ball x r := by
    exact ((compactChartPush_support T (affineCompactPull_compact (T.inverse x) A σ hσ hgs)
      hrefg).trans (image_mono ((affineCompactPull_support (T.inverse x) A σ hσ g).trans
        (image_mono hgin)))).trans hphysical
  have hZsupported : ∀ᵐ y ∂volume, y∉ball x r →
      H01_value Ω Z y=0 ∧ H01_gradient Ω Z y=0 := by
    exact H01_compactRepresentative_supported Z
      (scalarSource_lipschitz (compactChartPush_lipschitz T hT hF
        (affineCompactPull_lipschitz (T.inverse x) A σ hσ hg) hrefg) (σ^(d-2))⁻¹)
      (scalarSource_compact (compactChartPush_compact T
        (affineCompactPull_compact (T.inverse x) A σ hσ hgs) hrefg) (σ^(d-2))⁻¹)
      hZvalue ((scalarSource_support _ _).trans hgSupport)
  let D : TopologicalSpace.Opens (E d) := ⟨ball center (2*R),isOpen_ball⟩
  have hsmall : ball x r⊆(D : Set (E d)) := by
    intro y hy
    have ht := dist_triangle y x center
    change dist y x<r at hy
    change dist x center<R at hx
    change dist y center<2*R
    linarith
  have hDΩ : D≤Ω := by
    intro y hy
    exact hΩ (hB4 (hy.trans (by linarith : 2*R<4*R)))
  let Wcmp := compactSourceH01 hf hfs Ω ((hfSupport.trans hsmall).trans hDΩ)
  have hWcmpValue : (H01_value Ω Wcmp : E d → ℝ) =ᵐ[volume] f :=
    MemLp.coeFn_toLp (hf.continuous.memLp_of_hasCompactSupport hfs)
  have hWcmp : W₀=Wcmp := by
    apply H01_value_injective Ω
    exact Lp.ext (hWvalue.trans hWcmpValue.symm)
  let WI := insertedChartH01 T hT hF (T.inverse x) A σ hσ hpatch hw
    I.w.hasCompactSupport hwin Ω hΩ
  have hWI : WI=Wcmp := by
    apply H01_value_injective Ω
    apply Lp.ext
    exact (insertedChartH01_value_ae T hT hF (T.inverse x) A σ hσ hpatch hw
      I.w.hasCompactSupport hwin Ω hΩ).trans hWcmpValue.symm
  have hrawEnergy : ‖H01_gradient Ω Wcmp‖≤Ce/h := by
    rw [← hWI]
    exact (henergy k h s s₀ Cm Cz Cr κ I T hT hConvex hF (T.inverse x) A hA hAi
      σ hσ hpatch Ω hΩ CwLip hw).2 hσ1
  have hrawSignal : 3*s/4≤H01_dirichlet Ω Wcmp Z := by
    rw [← hWcmp,hpair]
    exact hsignal
  have hballΩ : ball center (4*R)⊆(Ω : Set (E d)) := hB4.trans hΩ
  let b := highTranslateTest Ω center R hballΩ b₀
  have hbCap : ∀ y, |b y|≤1 := by
    intro y
    rw [highTranslateTest_apply]
    have hb := reservedBallBump_range (highOriginDomain R)
      (highOriginBumpCenter (show 0<d by omega) R) (R/8) (by positivity)
      (highOriginBump_inside (show 0<d by omega) hR) (y-center)
    exact (abs_of_nonneg hb.1).trans_le hb.2
  have hbPeak : ∃ y, b y=1 := by
    refine ⟨center+highOriginBumpCenter (show 0<d by omega) R,?_⟩
    rw [highTranslateTest_apply,add_sub_cancel_left]
    exact reservedBallBump_peak _ _ _ _ _
  have hbSupport : tsupport (b : E d → ℝ)⊆ball center (4*R) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := highTranslateTest_support Ω center R hballΩ b₀ hy
    have hzB := b₀.tsupport_subset hz
    change dist z 0<4*R at hzB
    change dist (center+z) center<4*R
    simpa only [dist_eq_norm,add_sub_cancel_left,sub_zero] using hzB
  have hbDisjoint : Disjoint (D : Set (E d)) (tsupport (b : E d → ℝ)) := by
    apply Set.disjoint_left.mpr
    intro y hy hb
    obtain ⟨z,hz,rfl⟩ := highTranslateTest_support Ω center R hballΩ b₀ hb
    have hzSmall : z∈ball (0:E d) (7*R/2) := by
      change dist (center+z) center<2*R at hy
      rw [dist_eq_norm,add_sub_cancel_left] at hy
      rw [mem_ball,dist_zero_right]
      linarith
    exact Set.disjoint_left.mp (highOriginUnitBump_disjoint (show 0<d by omega) hR) hzSmall hz
  have hbEnergy : ‖H01_gradient Ω (H01_test Ω b)‖=Cb :=
    highTranslateTest_energy hd Ω center R hballΩ b₀
  obtain ⟨w,hwSupport,hwCap,hwUnit,hwSignal,hwEnergy⟩ :=
    exists_supported_signed_unit_source hf hfs hDΩ (hfSupport.trans hsmall)
      hcap b hbCap hbPeak hbDisjoint Z (by positivity : 0<s₀/4)
  have hSignal : s/2≤H01_dirichlet Ω (H01_test Ω w) Z := by
    change H01_dirichlet Ω Wcmp Z-s₀/4≤_ at hwSignal
    linarith [I.signalLower]
  have hEnergy : ‖H01_gradient Ω (H01_test Ω w)‖≤Csource*s/h := by
    change ‖H01_gradient Ω (H01_test Ω w)‖≤
      ‖H01_gradient Ω Wcmp‖+1+‖H01_gradient Ω (H01_test Ω b)‖ at hwEnergy
    rw [hbEnergy] at hwEnergy
    apply (hwEnergy.trans (add_le_add (add_le_add hrawEnergy le_rfl) le_rfl)).trans
    apply (le_div_iff₀ I.hPos).mpr
    have hfixed : (1+Cb)*h≤1+Cb := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left I.hLeOne
        (by linarith : 0≤1+Cb)
    have hnum : Ce+(1+Cb)*h≤Ce+1+Cb := by
      simpa only [add_assoc] using add_le_add (le_refl Ce) hfixed
    have hcharge : Ce+1+Cb≤Csource*s := by
      calc
        _=Csource*s₀ := by dsimp only [Csource]; field_simp [hs₀.ne']
        _≤Csource*s := mul_le_mul_of_nonneg_left I.signalLower hCsource.le
    calc
      (Ce/h+1+Cb)*h=Ce+(1+Cb)*h := by field_simp [I.hPos.ne']; ring
      _≤Ce+1+Cb := hnum
      _≤Csource*s := hcharge
  have hSupport : tsupport (w : E d → ℝ)⊆ball center (4*R) := by
    intro y hy
    rcases hwSupport hy with hyD | hyB
    · exact hyD.trans (by linarith : 2*R<4*R)
    · exact hbSupport hyB
  exact ⟨x,hx,A,hp,hFx,hDF,hDG,hA,hAi,hclear,hpatch,hphysical,
    CzLip,g,p,hg,hgs,hgin,hvalue,hgradient,hmatch,Z,w,
    hZvalue,hZgradient,hZsupported,hSupport,hwCap,hwUnit,hSignal,hEnergy,hB,herror,hreaction⟩

end RitzPk.Completion.Geometry.Host
