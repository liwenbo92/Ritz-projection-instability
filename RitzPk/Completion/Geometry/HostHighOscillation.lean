import RitzPk.Completion.Geometry.HostOscillationSelection
import RitzPk.Completion.Geometry.HostDifferenceNormalization

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Metric
open scoped NNReal ENNReal Distributions Topology

variable {d : ℕ}

/-- Pointwise local value equality of actual scalar representatives
derives both translated AE gradient equalities for the entire H01 dual. -/
theorem compactCoordinate_gradient_matching
    {f g χ : E d → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f)
    (hs : HasCompactSupport f) (Ω : TopologicalSpace.Opens (E d))
    (hin : tsupport f⊆(Ω : Set (E d)))
    {U : Set (E d)} (hU : IsOpen U) (he : EqOn f g U)
    (t : E d) (hinside : ∀ x∈tsupport χ, x∈U ∧ x+t∈U) :
    ∀ᵐ x ∂volume, x∈tsupport χ →
      H01_gradient Ω (compactSourceH01 hf hs Ω hin) x=gradient g x ∧
      H01_gradient Ω (compactSourceH01 hf hs Ω hin) (x+t)=gradient g (x+t) := by
  have hz := compactSourceH01_gradient_ae hf hs Ω hin
  have hzt := (measurePreserving_add_right (volume : Measure (E d)) t).quasiMeasurePreserving.ae hz
  have hlocal (x : E d) (hx : x∈U) : gradient f x=gradient g x := by
    have hnear : f=ᶠ[𝓝 x] g := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact he hy
    simp only [gradient,hnear.fderiv_eq]
  filter_upwards [hz,hzt] with x hx hxt hxχ
  obtain ⟨hxU,hxtU⟩ := hinside x hxχ
  exact ⟨hx.trans (hlocal x hxU),hxt.trans (hlocal (x+t) hxtU)⟩

theorem highBranchSource_of_coarseRepresentatives
    (hd : 0<d) (T : MappedCell d) {L : ℝ} (hL : ClosedCellBiLipschitz T L)
    (Ω : TopologicalSpace.Opens (E d)) (hΩ : (Ω : Set (E d))=interior T.cell)
    (center : E d) {R : ℝ} (hR : 0<R)
    (hball : ball center (4*R)⊆(Ω : Set (E d)))
    (f : Fin d → E d → ℝ) (C : Fin d → ℝ≥0)
    (hf : ∀ i, LipschitzWith (C i) (f i)) (hsf : ∀ i, HasCompactSupport (f i))
    (hfΩ : ∀ i, tsupport (f i)⊆(Ω : Set (E d)))
    (hcoord : ∀ i, EqOn (f i) (fun x => T.inverse x i) (ball center (4*R)))
    {χ : E d → ℝ} {K : ℝ≥0} (hχ : LipschitzWith K χ)
    (hχdiff : Differentiable ℝ χ) (hsχ : HasCompactSupport χ)
    (hcap : ∀ x, |χ x|≤1)
    (hχsupport : tsupport χ⊆ball center (3*R))
    (hplateau : ∀ x∈ball center (2*R), χ x=1)
    (b : TestFunction Ω ℝ ⊤) (hb : ∀ x, |b x|≤1) (hpeak : ∃ x, b x=1)
    (hdisj : Disjoint (ball center (7*R/2)) (tsupport (b : E d → ℝ)))
    {r η target : ℝ} (hr : 0<r) (hrR : r≤R/4) (hη : 0<η) (hTarget : 0<target)
    (hosc : η^2<rawInverseOscillation T center R r)
    (hcut : 16*(d : ℝ)*L^2*(physicalL2Size (gradient χ))^2*r^2≤η^2)
    (hscale : 32*(d : ℝ)*target*L*r≤η^2) :
    ∃ i : Fin d, ∃ W : TestFunction Ω ℝ ⊤,
      tsupport (W : E d → ℝ)⊆ball center (7*R/2)∪tsupport (b : E d → ℝ) ∧
      (∀ x, |W x|≤1) ∧
      eLpNorm (W : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d)))=1 ∧
      target≤H01_dirichlet Ω (H01_test Ω W)
        (compactSourceH01 (hf i) (hsf i) Ω (hfΩ i)) ∧
      ‖H01_gradient Ω (H01_test Ω W)‖≤
        24*Real.sqrt (d : ℝ)*target/η+1+‖H01_gradient Ω (H01_test Ω b)‖ := by
  let D : TopologicalSpace.Opens (E d) := ⟨ball center (7*R/2),isOpen_ball⟩
  have hDΩ : D≤Ω := (ball_subset_ball (by linarith : 7*R/2≤4*R)).trans hball
  have hinside : ball center (2*R+r)⊆interior T.cell := by
    rw [← hΩ]
    exact (ball_subset_ball (by linarith : 2*R+r≤4*R)).trans hball
  obtain ⟨t,ht,i,g,hg,he,hsize⟩ := exists_inverseOscillation_coordinate_translation hd
    T hL hχ hsχ hcap center R hr hinside hplateau hosc
  have htNorm : ‖t‖<r := by simpa only [mem_ball,dist_zero_right] using ht
  have hsource : tsupport (localizedDifference χ g t)⊆(D : Set (E d)) := by
    have hsmall := backwardDifference_support_ball (cutoffDifference_compact hsχ g t)
      ((cutoffDifference_support χ g t).trans hχsupport) htNorm.le hr.le
    exact hsmall.trans (ball_subset_ball (by linarith : 3*R+r≤7*R/2))
  have hχball : ∀ x∈tsupport χ, x∈ball center (4*R) ∧ x+t∈ball center (4*R) := by
    intro x hx
    have hx3 := hχsupport hx
    refine ⟨ball_subset_ball (by linarith : 3*R≤4*R) hx3,?_⟩
    rw [mem_ball] at hx3 ⊢
    have htri := dist_triangle (x+t) x center
    have heq : dist (x+t) x=‖t‖ := by rw [dist_eq_norm,add_sub_cancel_left]
    rw [heq] at htri
    linarith
  have hfg : EqOn (f i) g (ball center (4*R)) := by
    intro x hx
    have hxcell : x∈T.cell := interior_subset (by rw [← hΩ]; exact hball hx)
    exact (hcoord i hx).trans (he hxcell)
  have hmatch := compactCoordinate_gradient_matching (hf i) (hsf i) Ω (hfΩ i)
    isOpen_ball hfg t hχball
  obtain ⟨W,hWs,hWcap,hWunit,hWsignal,hWenergy⟩ :=
    exists_highDifference_signed_unit_of_radius hd hχ hχdiff hsχ hg hcap t D Ω
      hDΩ hsource (compactSourceH01 (hf i) (hsf i) Ω (hfΩ i)) hmatch b hb hpeak hdisj
      hη hTarget htNorm.le hsize.le hcut hscale
  exact ⟨i,W,hWs,hWcap,hWunit,hWsignal,hWenergy⟩

end RitzPk.Completion.Geometry.Host
