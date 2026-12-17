import RitzPk.Completion.Geometry.HostUnitSource
import RitzPk.Completion.Geometry.HostOscillationSelection
import RitzPk.Completion.Geometry.HostCoreClearance
import RitzPk.Completion.Core.AffineInsertionSource

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Metric
open scoped NNReal ENNReal Distributions Topology

variable {d : ℕ}

def highOriginDomain (R : ℝ) : TopologicalSpace.Opens (E d) :=
  ⟨ball 0 (4*R),isOpen_ball⟩

def highOriginCutoff (R : ℝ) (hR : 0<R) :
    TestFunction (highOriginDomain (d:=d) R) ℝ ⊤ := by
  let χ : ContDiffBump (0:E d) := ⟨2*R,5*R/2,by positivity,by linarith⟩
  refine ⟨χ,χ.contDiff,χ.hasCompactSupport,?_⟩
  rw [χ.tsupport_eq]
  exact closedBall_subset_ball (by linarith : 5*R/2 < 4*R)

theorem highOriginCutoff_support (R : ℝ) (hR : 0<R) :
    tsupport (highOriginCutoff (d:=d) R hR : E d → ℝ)=closedBall 0 (5*R/2) := by
  exact (show ContDiffBump (0:E d) from
    ⟨2*R,5*R/2,by positivity,by linarith⟩).tsupport_eq

theorem highOriginCutoff_cap (R : ℝ) (hR : 0<R) (x : E d) :
    |highOriginCutoff R hR x|≤1 := by
  let χ : ContDiffBump (0:E d) := ⟨2*R,5*R/2,by positivity,by linarith⟩
  change |χ x|≤1
  rw [abs_of_nonneg χ.nonneg]
  exact χ.le_one

theorem highOriginCutoff_plateau (R : ℝ) (hR : 0<R)
    {x : E d} (hx : x∈closedBall 0 (2*R)) : highOriginCutoff R hR x=1 := by
  exact (show ContDiffBump (0:E d) from
    ⟨2*R,5*R/2,by positivity,by linarith⟩).one_of_mem_closedBall hx

def highOriginBumpCenter (hd : 0<d) (R : ℝ) : E d :=
  (15*R/4) • standardCoordinateVector ⟨0,hd⟩

theorem highOriginBumpCenter_norm (hd : 0<d) {R : ℝ} (hR : 0<R) :
    ‖highOriginBumpCenter hd R‖=15*R/4 := by
  rw [highOriginBumpCenter,norm_smul,Real.norm_eq_abs,
    standardCoordinateVector_eq_basis,(EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one,
    mul_one,abs_of_pos (by positivity : 0<15*R/4)]

theorem highOriginBump_inside (hd : 0<d) {R : ℝ} (hR : 0<R) :
    closedBall (highOriginBumpCenter hd R) (R/8)⊆
      (highOriginDomain (d:=d) R : Set (E d)) := by
  intro x hx
  have ht := dist_triangle x (highOriginBumpCenter hd R) 0
  rw [dist_zero_right (highOriginBumpCenter hd R),highOriginBumpCenter_norm hd hR] at ht
  change dist x 0<4*R
  change dist x (highOriginBumpCenter hd R)≤R/8 at hx
  linarith

def highOriginUnitBump (hd : 0<d) (R : ℝ) (hR : 0<R) :
    TestFunction (highOriginDomain (d:=d) R) ℝ ⊤ :=
  reservedBallBump (highOriginDomain (d:=d) R) (highOriginBumpCenter hd R) (R/8)
    (by positivity) (highOriginBump_inside hd hR)

theorem highOriginUnitBump_disjoint (hd : 0<d) {R : ℝ} (hR : 0<R) :
    Disjoint (ball (0:E d) (7*R/2))
      (tsupport (highOriginUnitBump hd R hR : E d → ℝ)) := by
  apply Set.disjoint_left.mpr
  intro x hx hb
  have hsupport := reservedBallBump_support (highOriginDomain (d:=d) R)
    (highOriginBumpCenter hd R) (R/8) (by positivity) (highOriginBump_inside hd hR)
  change x∈tsupport (highOriginUnitBump hd R hR : E d → ℝ) at hb
  rw [highOriginUnitBump,hsupport] at hb
  have ht := dist_triangle (highOriginBumpCenter hd R) x 0
  rw [dist_zero_right,highOriginBumpCenter_norm hd hR,
    dist_comm (highOriginBumpCenter hd R) x] at ht
  change dist x 0<7*R/2 at hx
  change dist x (highOriginBumpCenter hd R)≤R/8 at hb
  linarith

theorem highTranslation_domain (Ω : TopologicalSpace.Opens (E d))
    (center : E d) (R : ℝ) (hball : ball center (4*R)⊆(Ω : Set (E d))) :
    similarityImageOpen (LinearIsometryEquiv.refl ℝ (E d)) center
      (by norm_num : (1:ℝ)≠0) (highOriginDomain (d:=d) R) ≤ Ω := by
  rintro _ ⟨x,hx,rfl⟩
  apply hball
  change dist (center+(1:ℝ) • x) center<4*R
  change dist x 0 < 4*R at hx
  simpa only [one_smul,dist_eq_norm,add_sub_cancel_left,sub_zero] using! hx

def highTranslateTest (Ω : TopologicalSpace.Opens (E d))
    (center : E d) (R : ℝ) (hball : ball center (4*R)⊆(Ω : Set (E d)))
    (φ : TestFunction (highOriginDomain (d:=d) R) ℝ ⊤) : TestFunction Ω ℝ ⊤ :=
  affineExtendTest (highTranslation_domain Ω center R hball)
    (similarityTestFunction (LinearIsometryEquiv.refl ℝ (E d)) center
      (by norm_num : (1:ℝ)≠0) (highOriginDomain (d:=d) R) φ)

theorem highTranslateTest_apply (Ω : TopologicalSpace.Opens (E d))
    (center : E d) (R : ℝ) (hball : ball center (4*R)⊆(Ω : Set (E d)))
    (φ : TestFunction (highOriginDomain (d:=d) R) ℝ ⊤) (x : E d) :
    highTranslateTest Ω center R hball φ x=φ (x-center) := by
  change φ ((1:ℝ)⁻¹ • (x-center))=φ (x-center)
  rw [inv_one,one_smul]

theorem highTranslateTest_support (Ω : TopologicalSpace.Opens (E d))
    (center : E d) (R : ℝ) (hball : ball center (4*R)⊆(Ω : Set (E d)))
    (φ : TestFunction (highOriginDomain (d:=d) R) ℝ ⊤) :
    tsupport (highTranslateTest Ω center R hball φ : E d → ℝ)⊆
      (fun x => center+x) '' tsupport (φ : E d → ℝ) := by
  have h := similarityTransport_tsupport_subset (LinearIsometryEquiv.refl ℝ (E d))
    center (by norm_num : (1:ℝ)≠0) φ.hasCompactSupport
  have he : similarityMap (LinearIsometryEquiv.refl ℝ (E d)) center 1 = (fun x => center + x) := by
    funext x
    simp [similarityMap]
  rw [he] at h
  exact h

theorem highTranslateTest_energy (hd : 2≤d)
    (Ω : TopologicalSpace.Opens (E d)) (center : E d) (R : ℝ)
    (hball : ball center (4*R)⊆(Ω : Set (E d)))
    (φ : TestFunction (highOriginDomain (d:=d) R) ℝ ⊤) :
    ‖H01_gradient Ω (H01_test Ω (highTranslateTest Ω center R hball φ))‖=
      ‖H01_gradient (highOriginDomain (d:=d) R) (H01_test _ φ)‖ := by
  rw [highTranslateTest,affineExtendTest_gradient]
  have he := similarityTestFunction_gradient_norm_sq hd
    (LinearIsometryEquiv.refl ℝ (E d)) center (by norm_num : (0:ℝ)<1)
    (highOriginDomain (d:=d) R) φ
  simp only [one_pow,one_mul] at he
  nlinarith [norm_nonneg (H01_gradient (highOriginDomain (d:=d) R) (H01_test _ φ)),
    norm_nonneg (H01_gradient (similarityImageOpen
      (LinearIsometryEquiv.refl ℝ (E d)) center (by norm_num : (1:ℝ)≠0)
      (highOriginDomain (d:=d) R)) (H01_test _ (similarityTestFunction
        (LinearIsometryEquiv.refl ℝ (E d)) center (by norm_num : (1:ℝ)≠0)
        (highOriginDomain (d:=d) R) φ)))]

theorem smoothTest_gradient_size (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) :
    ‖H01_gradient Ω (H01_test Ω φ)‖=physicalL2Size (gradient φ) :=
  toLp_norm_physicalL2Size (test_memLp_gradient Ω φ)

/-- Every quantitative datum is chosen before the centre and the open
host. The two functions are actual translates of the fixed origin tests. -/
theorem exists_highCutoffs_uniform (hd : 2≤d) {R : ℝ} (hR : 0<R) :
    ∃ K : ℝ≥0, ∃ Cχ Cb : ℝ, 0≤Cχ ∧ 0≤Cb ∧
      ∀ (Ω : TopologicalSpace.Opens (E d)) (center : E d),
      ball center (4*R)⊆(Ω : Set (E d)) →
      ∃ χ : TestFunction Ω ℝ ⊤, ∃ b : TestFunction Ω ℝ ⊤,
        LipschitzWith K (χ : E d → ℝ) ∧
        (∀ x, |χ x|≤1) ∧
        tsupport (χ : E d → ℝ)⊆ball center (3*R) ∧
        (∀ x∈ball center (2*R),χ x=1) ∧
        physicalL2Size (gradient χ)=Cχ ∧
        (∀ x, |b x|≤1) ∧ (∃ x,b x=1) ∧
        Disjoint (ball center (7*R/2)) (tsupport (b : E d → ℝ)) ∧
        ‖H01_gradient Ω (H01_test Ω b)‖=Cb := by
  let χ₀ := highOriginCutoff (d:=d) R hR
  let b₀ := highOriginUnitBump (show 0<d by omega) R hR
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    χ₀.hasCompactSupport χ₀.contDiff (by simp)
  let Cχ := ‖H01_gradient (highOriginDomain (d:=d) R) (H01_test _ χ₀)‖
  let Cb := ‖H01_gradient (highOriginDomain (d:=d) R) (H01_test _ b₀)‖
  refine ⟨K,Cχ,Cb,norm_nonneg _,norm_nonneg _,?_⟩
  intro Ω center hball
  let χ := highTranslateTest Ω center R hball χ₀
  let b := highTranslateTest Ω center R hball b₀
  have hχapply (x : E d) : χ x=χ₀ (x-center) := highTranslateTest_apply Ω center R hball χ₀ x
  have hbapply (x : E d) : b x=b₀ (x-center) := highTranslateTest_apply Ω center R hball b₀ x
  have hχlip : LipschitzWith K (χ : E d → ℝ) := by
    convert translated_lipschitz hK (-center) using 1
    ext x
    rw [hχapply,sub_eq_add_neg]
  have hχsupport : tsupport (χ : E d → ℝ)⊆ball center (3*R) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := highTranslateTest_support Ω center R hball χ₀ hx
    rw [highOriginCutoff_support] at hy
    change dist (center+y) center<3*R
    rw [dist_eq_norm,add_sub_cancel_left]
    have hy' : ‖y‖≤5*R/2 := by simpa only [mem_closedBall,dist_zero_right] using hy
    linarith
  refine ⟨χ,b,hχlip,?_,hχsupport,?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [hχapply]
    exact highOriginCutoff_cap R hR (x-center)
  · intro x hx
    rw [hχapply]
    apply highOriginCutoff_plateau R hR
    simpa only [mem_closedBall,mem_ball,dist_eq_norm,sub_zero] using hx.le
  · rw [← smoothTest_gradient_size]
    exact highTranslateTest_energy hd Ω center R hball χ₀
  · intro x
    rw [hbapply]
    have hh := reservedBallBump_range (highOriginDomain (d:=d) R)
      (highOriginBumpCenter (show 0<d by omega) R) (R/8) (by positivity)
      (highOriginBump_inside (show 0<d by omega) hR) (x-center)
    exact (abs_of_nonneg hh.1).trans_le hh.2
  · refine ⟨center+highOriginBumpCenter (show 0<d by omega) R,?_⟩
    rw [hbapply,add_sub_cancel_left]
    exact reservedBallBump_peak _ _ _ _ _
  · apply Set.disjoint_left.mpr
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := highTranslateTest_support Ω center R hball b₀ hb
    apply Set.disjoint_left.mp (highOriginUnitBump_disjoint (show 0<d by omega) hR) _ hy
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hx
  · exact highTranslateTest_energy hd Ω center R hball b₀

/-- A fixed reference inball and a class Lipschitz ceiling supply the
actual four-radius physical clearance for every normalized host. -/
theorem normalized_high_ball (H : NormalizedHost d)
    (hU : (H.U : Set (E d))=interior H.chart.cell)
    (hF : MapsTo H.chart.forward (interior H.chart.refCell) (interior H.chart.cell))
    {p : E d} {ρ L : ℝ} (hρ : 0<ρ) (hL : 0<L) (hHL : H.L≤L)
    (hball : closedBall p ρ⊆H.chart.refCell) :
    0<ρ/(8*L) ∧
      ball (H.chart.forward p) (4*(ρ/(8*L)))⊆(H.U : Set (E d)) := by
  refine ⟨by positivity,?_⟩
  have he : 4*(ρ/(8*L))=ρ/(2*L) := by field_simp [hL.ne']; ring
  rw [he]
  exact ball_subset_closedBall.trans (normalized_closedBall_subset H hU hF hρ hL hHL hball)

end RitzPk.Completion.Geometry.Host
