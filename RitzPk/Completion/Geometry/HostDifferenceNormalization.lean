import RitzPk.Completion.Geometry.HostDifferenceBounds
import RitzPk.Completion.Geometry.HostSmoothUnit

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped NNReal ENNReal Distributions Topology

variable {d : ℕ}

theorem scalarSource_lipschitz {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (a : ℝ) :
    LipschitzWith (‖a‖₊*C) (fun x => a*f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,show a*f x-a*f y=a*(f x-f y) by ring,norm_mul,NNReal.coe_mul]
  change ‖a‖*‖f x-f y‖≤(‖a‖*(C : ℝ))*dist x y
  have hb : ‖f x-f y‖≤(C : ℝ)*dist x y := by
    simpa only [dist_eq_norm] using hf.dist_le_mul x y
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hb (norm_nonneg a)

theorem scalarSource_support (a : ℝ) (f : E d → ℝ) :
    tsupport (fun x => a*f x)⊆tsupport f := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply subset_tsupport f
  intro hz
  exact hx (by simp only [hz,mul_zero])

theorem scalarSource_compact {f : E d → ℝ} (hs : HasCompactSupport f) (a : ℝ) :
    HasCompactSupport (fun x => a*f x) :=
  hs.isCompact.of_isClosed_subset (isClosed_tsupport _) (scalarSource_support a f)

theorem scalarSource_gradient_ae {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (a : ℝ) :
    gradient (fun x => a*f x)=ᵐ[volume] (fun x => a • gradient f x) := by
  filter_upwards [hf.ae_differentiableAt (μ := volume)] with x hx
  unfold gradient
  rw [(hx.hasFDerivAt.const_mul a).fderiv,map_smul]

/-- Scaling preserves the actual value-gradient graph, not merely a
formal bilinear certificate. -/
theorem compactSourceH01_scalar {f : E d → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (hs : HasCompactSupport f)
    (Ω : TopologicalSpace.Opens (E d)) (hin : tsupport f⊆(Ω : Set (E d))) (a : ℝ) :
    compactSourceH01 (scalarSource_lipschitz hf a) (scalarSource_compact hs a)
      Ω ((scalarSource_support a f).trans hin)=a • compactSourceH01 hf hs Ω hin := by
  apply Subtype.ext
  apply Prod.ext
  · change ((scalarSource_lipschitz hf a).continuous.memLp_of_hasCompactSupport
        (scalarSource_compact hs a)).toLp (fun x => a*f x)=
      a • (hf.continuous.memLp_of_hasCompactSupport hs).toLp f
    exact MemLp.toLp_const_smul a (hf.continuous.memLp_of_hasCompactSupport hs)
  · let hG := RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2
    let hGa := RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient
      (scalarSource_lipschitz hf a) (scalarSource_compact hs a) 2
    change hGa.toLp (gradient (fun x => a*f x))=a • hG.toLp (gradient f)
    rw [← MemLp.toLp_const_smul a hG]
    apply Lp.ext
    filter_upwards [hGa.coeFn_toLp,(hG.const_smul a).coeFn_toLp,
      scalarSource_gradient_ae hf a] with x hx hy hd
    rw [hx,hy,hd]
    rfl

/-- Actual quantitative high-branch source. The only local dual input
is its gradient equality with the inverse coordinate in the source
region. X and the cutoff cost are literal physical L2 quantities. -/
theorem exists_highDifference_signed_unit
    {χ g : E d → ℝ} {K L : ℝ≥0}
    (hχ : LipschitzWith K χ) (hχdiff : Differentiable ℝ χ)
    (hs : HasCompactSupport χ) (hg : LipschitzWith L g)
    (hcap : ∀ x, |χ x|≤1) (t : E d)
    (D Ω : TopologicalSpace.Opens (E d)) (hDΩ : D≤Ω)
    (hin : tsupport (localizedDifference χ g t)⊆(D : Set (E d)))
    (z : H01 Ω)
    (hmatch : ∀ᵐ x ∂volume, x∈tsupport χ →
      H01_gradient Ω z x=gradient g x ∧
      H01_gradient Ω z (x+t)=gradient g (x+t))
    (b : TestFunction Ω ℝ ⊤) (hb : ∀ x, |b x|≤1) (hpeak : ∃ x, b x=1)
    (hdisj : Disjoint (D : Set (E d)) (tsupport (b : E d → ℝ)))
    {T : ℝ} (hT : 0<T)
    (hX : 0<physicalL2Size (cutoffGradientDifference χ g t))
    (hcut : 4*((L : ℝ)*‖t‖)*physicalL2Size (gradient χ)≤
      physicalL2Size (cutoffGradientDifference χ g t))
    (hscale : 16*T*(L : ℝ)*‖t‖≤
      (physicalL2Size (cutoffGradientDifference χ g t))^2) :
    ∃ W : TestFunction Ω ℝ ⊤,
      tsupport (W : E d → ℝ)⊆(D : Set (E d))∪tsupport (b : E d → ℝ) ∧
      (∀ x, |W x|≤1) ∧
      eLpNorm (W : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d)))=1 ∧
      T≤H01_dirichlet Ω (H01_test Ω W) z ∧
      ‖H01_gradient Ω (H01_test Ω W)‖≤
        24*T/physicalL2Size (cutoffGradientDifference χ g t)+1+
          ‖H01_gradient Ω (H01_test Ω b)‖ := by
  let X := physicalL2Size (cutoffGradientDifference χ g t)
  let Y := ((L : ℝ)*‖t‖)*physicalL2Size (gradient χ)
  let φ := localizedDifference χ g t
  let hφ := localizedDifference_lipschitz hχ hg hcap t
  let hsφ := localizedDifference_compact hs g t
  let u := compactSourceH01 hφ hsφ Ω (hin.trans hDΩ)
  let a := 8*T/X^2
  let f : E d → ℝ := fun x => a*φ x
  have hX' : 0<X := hX
  have hXsq : 0<X^2 := sq_pos_of_pos hX'
  have ha : 0≤a := (div_pos (by positivity) hXsq).le
  have hcut' : 4*Y≤X := by simpa only [Y,mul_assoc] using hcut
  have hest := localizedDifference_estimates hχ hχdiff hs hg hcap t Ω
    (hin.trans hDΩ) z hmatch
  change X^2-2*X*Y≤H01_dirichlet Ω u z ∧ ‖H01_gradient Ω u‖≤2*X+4*Y at hest
  have hpair : X^2/4≤H01_dirichlet Ω u z := by
    have hp := mul_le_mul_of_nonneg_left hcut' hX'.le
    nlinarith [hest.1,sq_nonneg X]
  have henergy : ‖H01_gradient Ω u‖≤3*X := by linarith [hest.2]
  have hfcap : ∀ x, |f x|≤1 := by
    intro x
    have hc := localizedDifference_bound hg hcap t x
    change |a*φ x|≤1
    rw [abs_mul,abs_of_nonneg ha]
    calc
      _ ≤ a*(2*(L : ℝ)*‖t‖) := mul_le_mul_of_nonneg_left hc ha
      _ = (16*T*(L : ℝ)*‖t‖)/X^2 := by dsimp [a]; ring
      _ ≤ 1 := (div_le_one hXsq).mpr hscale
  let hf := scalarSource_lipschitz hφ a
  let hsf := scalarSource_compact hsφ a
  have hfs : tsupport f⊆(D : Set (E d)) := (scalarSource_support a φ).trans hin
  have hueq : compactSourceH01 hf hsf Ω (hfs.trans hDΩ)=a • u :=
    compactSourceH01_scalar hφ hsφ Ω (hin.trans hDΩ) a
  have hfpair : 2*T≤H01_dirichlet Ω (compactSourceH01 hf hsf Ω (hfs.trans hDΩ)) z := by
    rw [hueq,H01_dirichlet,map_smul,real_inner_smul_left]
    change 2*T≤a*H01_dirichlet Ω u z
    have hscaled := mul_le_mul_of_nonneg_left hpair ha
    have he : a*(X^2/4)=2*T := by
      dsimp [a]
      field_simp [hX'.ne'] <;> ring
    rwa [he] at hscaled
  have hfenergy : ‖H01_gradient Ω (compactSourceH01 hf hsf Ω (hfs.trans hDΩ))‖≤
      24*T/X := by
    rw [hueq,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    calc
      _ ≤ a*(3*X) := mul_le_mul_of_nonneg_left henergy ha
      _ = 24*T/X := by
        dsimp [a]
        field_simp [hX'.ne'] <;> ring
  obtain ⟨W,hsW,hcapW,hunitW,hpairW,henergyW⟩ :=
    exists_supported_signed_unit_source hf hsf hDΩ hfs hfcap b hb hpeak hdisj z hT
  refine ⟨W,hsW,hcapW,hunitW,?_,?_⟩
  · linarith
  · exact henergyW.trans (add_le_add (add_le_add hfenergy le_rfl) le_rfl)

/-- The radius restrictions imply the measured-source checks. The
dimension factor is explicit and the reciprocal energy estimate follows
from the actual positive oscillation size, with no guessed lower bound. -/
theorem highDifference_radius_checks {D L r η T X C : ℝ}
    (hD : 0<D) (hL : 0≤L) (hr : 0≤r) (hη : 0<η) (hT : 0<T)
    (hX : 0≤X) (hC : 0≤C) (hosc : η^2≤D*X^2)
    (hcut : 16*D*L^2*C^2*r^2≤η^2)
    (hscale : 16*D*T*L*r≤η^2) :
    0<X ∧ 4*L*r*C≤X ∧ 16*T*L*r≤X^2 ∧
      24*T/X≤24*Real.sqrt D*T/η := by
  have hXpos : 0<X := by
    by_contra hn
    have hz : X=0 := le_antisymm (not_lt.mp hn) hX
    rw [hz,zero_pow (by decide : 2≠0),mul_zero] at hosc
    nlinarith [sq_pos_of_pos hη]
  have hcut' : 4*L*r*C≤X := by
    apply (sq_le_sq₀ (by positivity : 0≤4*L*r*C) hX).mp
    apply (mul_le_mul_iff_right₀ hD).mp
    calc
      D*(4*L*r*C)^2=16*D*L^2*C^2*r^2 := by ring
      _ ≤ η^2 := hcut
      _ ≤ D*X^2 := hosc
  have hscale' : 16*T*L*r≤X^2 := by
    apply (mul_le_mul_iff_right₀ hD).mp
    calc
      D*(16*T*L*r)=16*D*T*L*r := by ring
      _ ≤ η^2 := hscale
      _ ≤ D*X^2 := hosc
  have hroot : 0<Real.sqrt D := Real.sqrt_pos.mpr hD
  have hηX : η≤Real.sqrt D*X := by
    apply (sq_le_sq₀ hη.le (mul_nonneg hroot.le hX)).mp
    rw [mul_pow,Real.sq_sqrt hD.le]
    exact hosc
  refine ⟨hXpos,hcut',hscale',?_⟩
  apply (div_le_div_iff₀ hXpos hη).mpr
  have hm := mul_le_mul_of_nonneg_left hηX (by positivity : 0≤24*T)
  nlinarith

theorem exists_highDifference_signed_unit_of_radius
    {χ g : E d → ℝ} {K L : ℝ≥0}
    (hd : 0<d) (hχ : LipschitzWith K χ) (hχdiff : Differentiable ℝ χ)
    (hs : HasCompactSupport χ) (hg : LipschitzWith L g)
    (hcap : ∀ x, |χ x|≤1) (t : E d)
    (D Ω : TopologicalSpace.Opens (E d)) (hDΩ : D≤Ω)
    (hin : tsupport (localizedDifference χ g t)⊆(D : Set (E d)))
    (z : H01 Ω)
    (hmatch : ∀ᵐ x ∂volume, x∈tsupport χ →
      H01_gradient Ω z x=gradient g x ∧
      H01_gradient Ω z (x+t)=gradient g (x+t))
    (b : TestFunction Ω ℝ ⊤) (hb : ∀ x, |b x|≤1) (hpeak : ∃ x, b x=1)
    (hdisj : Disjoint (D : Set (E d)) (tsupport (b : E d → ℝ)))
    {η T r : ℝ} (hη : 0<η) (hT : 0<T) (ht : ‖t‖≤r)
    (hosc : η^2≤(d : ℝ)*(physicalL2Size (cutoffGradientDifference χ g t))^2)
    (hcut : 16*(d : ℝ)*(L : ℝ)^2*(physicalL2Size (gradient χ))^2*r^2≤η^2)
    (hscale : 32*(d : ℝ)*T*(L : ℝ)*r≤η^2) :
    ∃ W : TestFunction Ω ℝ ⊤,
      tsupport (W : E d → ℝ)⊆(D : Set (E d))∪tsupport (b : E d → ℝ) ∧
      (∀ x, |W x|≤1) ∧
      eLpNorm (W : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d)))=1 ∧
      T≤H01_dirichlet Ω (H01_test Ω W) z ∧
      ‖H01_gradient Ω (H01_test Ω W)‖≤
        24*Real.sqrt (d : ℝ)*T/η+1+‖H01_gradient Ω (H01_test Ω b)‖ := by
  have hdR : 0<(d : ℝ) := by exact_mod_cast hd
  have hr : 0≤r := (norm_nonneg t).trans ht
  have hscale16 : 16*(d : ℝ)*T*(L : ℝ)*r≤η^2 := by
    have hn : 0≤(d : ℝ)*T*(L : ℝ)*r := by positivity
    nlinarith
  obtain ⟨hX,hcutX,hscaleX,henergyX⟩ := highDifference_radius_checks hdR
    L.coe_nonneg hr hη hT (physicalL2Size_nonneg _)
    (physicalL2Size_nonneg _) hosc hcut hscale16
  have hcutT : 4*((L : ℝ)*‖t‖)*physicalL2Size (gradient χ)≤
      physicalL2Size (cutoffGradientDifference χ g t) := by
    apply le_trans _ hcutX
    have hm := mul_le_mul_of_nonneg_left ht
      (by have := physicalL2Size_nonneg (gradient χ); positivity : 0≤4*(L : ℝ)*physicalL2Size (gradient χ))
    nlinarith
  have hscaleT : 16*T*(L : ℝ)*‖t‖≤
      (physicalL2Size (cutoffGradientDifference χ g t))^2 :=
    (mul_le_mul_of_nonneg_left ht (by positivity)).trans hscaleX
  obtain ⟨W,hWsupport,hWcap,hWunit,hWsignal,hWenergy⟩ :=
    exists_highDifference_signed_unit hχ hχdiff hs hg hcap t D Ω hDΩ hin z
      hmatch b hb hpeak hdisj hT hX hcutT hscaleT
  exact ⟨W,hWsupport,hWcap,hWunit,hWsignal,
    hWenergy.trans (add_le_add (add_le_add henergyX le_rfl) le_rfl)⟩

end RitzPk.Completion.Geometry.Host
