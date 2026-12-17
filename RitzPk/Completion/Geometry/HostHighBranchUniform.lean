import RitzPk.Completion.Geometry.HostHighCutoffs
import RitzPk.Completion.Geometry.HostHighOscillation
import RitzPk.Completion.Geometry.HostCutoff

/-!
# Uniform radius and source budget in the actual high branch

The radius is literally c*h^2/s, the oscillation threshold is (epsilon*h)^2,
and the target signal is s. The coefficient c and source-energy constant
are chosen before every map, coarse representative, h and s. All cutoff
and reserved-unit geometry is actually constructed by HostHighCutoffs.

The remaining inputs f_i are genuine compact Lipschitz inverse-coordinate
representatives, not dual/source/reaction conclusions. Their actual
coarse finite-element construction and full free-probe reaction remain
separate geometric duties. No original H10 producer is replaced here.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Metric
open scoped NNReal ENNReal Distributions Topology

variable {d : ℕ}

/-- Both smallness inequalities use the actual same radius. No
parameter-dependent choice of the coefficient is hidden in the proof. -/
theorem exists_highRadiusCoefficient (hd : 0<d)
    {R L Cχ ε s₀ : ℝ} (hR : 0<R) (hL : 0<L) (hCχ : 0≤Cχ)
    (hε : 0<ε) (hs₀ : 0<s₀) :
    ∃ c : ℝ, 0<c ∧ ∀ h s : ℝ, 0<h → h≤1 → s₀≤s →
      0<c*h^2/s ∧ c*h^2/s≤R/4 ∧ 0<ε*h ∧
      16*(d : ℝ)*L^2*Cχ^2*(c*h^2/s)^2≤(ε*h)^2 ∧
      32*(d : ℝ)*s*L*(c*h^2/s)≤(ε*h)^2 := by
  have hdR : (0:ℝ)<d := by exact_mod_cast hd
  let A : ℝ := 4*((d : ℝ)+1)*(L+1)*(Cχ+1)
  have hA : 0<A := by dsimp [A]; positivity
  let c : ℝ := min (R*s₀/4) (min (ε*s₀/A) (ε^2/(32*(d : ℝ)*L)))
  have hc : 0<c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hcR : c≤R*s₀/4 := min_le_left _ _
  have hcA : c≤ε*s₀/A := (min_le_right _ _).trans (min_le_left _ _)
  have hcT : c≤ε^2/(32*(d : ℝ)*L) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c,hc,?_⟩
  intro h s hh hh1 hs
  have hspos : 0<s := hs₀.trans_le hs
  have hhSq : h^2≤h := by nlinarith
  have hr : 0<c*h^2/s := by positivity
  have hrh : c*h^2/s≤c*h/s₀ := by
    apply (div_le_div_iff₀ hspos hs₀).mpr
    have hhprod := mul_le_mul_of_nonneg_left hhSq hc.le
    have hss := mul_le_mul_of_nonneg_left hs (mul_nonneg hc.le hh.le)
    nlinarith [mul_le_mul_of_nonneg_right hhprod hs₀.le]
  have hcR' : c/s₀≤R/4 := by
    apply (div_le_iff₀ hs₀).mpr
    nlinarith [hcR]
  have hrR : c*h^2/s≤R/4 := by
    calc
      c*h^2/s≤c*h/s₀ := hrh
      _≤c/s₀ := div_le_div_of_nonneg_right (by nlinarith) hs₀.le
      _≤R/4 := hcR'
  have hcutFactor : 16*(d : ℝ)*L^2*Cχ^2≤A^2 := by
    calc
      16*(d : ℝ)*L^2*Cχ^2≤16*((d : ℝ)+1)^2*(L+1)^2*(Cχ+1)^2 := by
        gcongr <;> nlinarith [sq_nonneg (d : ℝ),sq_nonneg L,sq_nonneg Cχ]
      _=A^2 := by dsimp [A]; ring
  have hcA' : A*c≤ε*s₀ := by
    have hh := (le_div_iff₀ hA).mp hcA
    nlinarith
  have hAr : A*(c*h^2/s)≤ε*h := by
    calc
      A*(c*h^2/s)≤A*(c*h/s₀) := mul_le_mul_of_nonneg_left hrh hA.le
      _=(A*c)*h/s₀ := by ring
      _≤(ε*s₀)*h/s₀ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcA' hh.le) hs₀.le
      _=ε*h := by field_simp [hs₀.ne']
  have hcut : 16*(d : ℝ)*L^2*Cχ^2*(c*h^2/s)^2≤(ε*h)^2 := by
    calc
      _≤A^2*(c*h^2/s)^2 := mul_le_mul_of_nonneg_right hcutFactor (sq_nonneg _)
      _=(A*(c*h^2/s))^2 := by ring
      _≤(ε*h)^2 := by nlinarith [mul_nonneg hA.le hr.le]
  have hcT' : 32*(d : ℝ)*L*c≤ε^2 := by
    have hh := (le_div_iff₀ (by positivity : 0<32*(d : ℝ)*L)).mp hcT
    rwa [mul_comm] at hh
  have hscale : 32*(d : ℝ)*s*L*(c*h^2/s)≤(ε*h)^2 := by
    calc
      32*(d : ℝ)*s*L*(c*h^2/s)=(32*(d : ℝ)*L*c)*h^2 := by
        field_simp [hspos.ne']
      _≤ε^2*h^2 := mul_le_mul_of_nonneg_right hcT' (sq_nonneg h)
      _=(ε*h)^2 := by ring
  exact ⟨hr,hrR,mul_pos hε hh,hcut,hscale⟩

/-- Actual high-branch smooth sources with constants before all hosts
and input scales. The selected dual is the exact graph of one supplied
coarse coordinate function, so later Pk and reaction facts can be used
on that same object without a new dual-selection premise. -/
theorem exists_highBranch_source_uniform (hd : 2≤d)
    {R L ε s₀ : ℝ} (hR : 0<R) (hL : 0<L) (hε : 0<ε) (hs₀ : 0<s₀) :
    ∃ c Cenergy : ℝ, 0<c ∧ 0<Cenergy ∧
      ∀ (T : MappedCell d), ClosedCellBiLipschitz T L →
      ∀ (Ω : TopologicalSpace.Opens (E d)), (Ω : Set (E d))=interior T.cell →
      ∀ center : E d, ball center (4*R)⊆(Ω : Set (E d)) →
      ∀ (f : Fin d → E d → ℝ) (K : Fin d → ℝ≥0)
        (hf : ∀ i, LipschitzWith (K i) (f i))
        (hsf : ∀ i, HasCompactSupport (f i))
        (hfΩ : ∀ i, tsupport (f i)⊆(Ω : Set (E d))),
      (∀ i, EqOn (f i) (fun x => T.inverse x i) (ball center (4*R))) →
      ∀ h s : ℝ, 0<h → h≤1 → s₀≤s →
      (ε*h)^2<rawInverseOscillation T center R (c*h^2/s) →
      ∃ i : Fin d, ∃ W : TestFunction Ω ℝ ⊤,
        (∀ x,|W x|≤1) ∧
        eLpNorm (W : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d)))=1 ∧
        s≤H01_dirichlet Ω (H01_test Ω W)
          (compactSourceH01 (hf i) (hsf i) Ω (hfΩ i)) ∧
        ‖H01_gradient Ω (H01_test Ω W)‖≤Cenergy*s/h := by
  obtain ⟨Kχ,Cχ,Cb,hCχ,hCb,hcutoffs⟩ := exists_highCutoffs_uniform hd hR
  obtain ⟨c,hc,hsmall⟩ := exists_highRadiusCoefficient (show 0<d by omega)
    hR hL hCχ hε hs₀
  let Cenergy : ℝ := 24*Real.sqrt (d : ℝ)/ε+1+(1+Cb)/s₀
  have hCe : 0<Cenergy := by dsimp [Cenergy]; positivity
  refine ⟨c,Cenergy,hc,hCe,?_⟩
  intro T hT Ω hΩ center hball f K hf hsf hfΩ hcoord h s hh hh1 hs hosc
  have hspos : 0<s := hs₀.trans_le hs
  obtain ⟨χ,b,hχ,hχcap,hχsupp,hχone,hχsize,hb,hpeak,hdisj,hbsize⟩ := hcutoffs Ω center hball
  obtain ⟨hr,hrR,hη,hcut,hscale⟩ := hsmall h s hh hh1 hs
  have hcut' : 16*(d : ℝ)*L^2*(physicalL2Size (gradient χ))^2*(c*h^2/s)^2≤(ε*h)^2 := by
    rw [hχsize]
    exact hcut
  obtain ⟨i,W,hWs,hWcap,hWunit,hWsignal,hWenergy⟩ :=
    highBranchSource_of_coarseRepresentatives (show 0<d by omega) T hT Ω hΩ
      center hR hball f K hf hsf hfΩ hcoord hχ
      (χ.contDiff.differentiable (by simp)) χ.hasCompactSupport hχcap hχsupp hχone
      b hb hpeak hdisj hr hrR hη hspos hosc hcut' hscale
  refine ⟨i,W,hWcap,hWunit,hWsignal,hWenergy.trans ?_⟩
  rw [hbsize]
  have hcharge := fixed_energy_charged (show 0≤1+Cb by linarith) hs₀ hs hh hh1
  have he : 24*Real.sqrt (d : ℝ)*s/(ε*h)+1+Cb=
      (24*Real.sqrt (d : ℝ)/ε)*s/h+(1+Cb) := by
    field_simp [hε.ne',hh.ne']; ring
  rw [he]
  calc
    (24*Real.sqrt (d : ℝ)/ε)*s/h+(1+Cb)≤
        (24*Real.sqrt (d : ℝ)/ε)*s/h+(1+(1+Cb)/s₀)*s/h :=
      add_le_add le_rfl hcharge
    _=Cenergy*s/h := by dsimp [Cenergy]; ring

end RitzPk.Completion.Geometry.Host
