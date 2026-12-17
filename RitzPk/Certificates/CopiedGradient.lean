import RitzPk.Geometry.PhysicalSimilarity
import RitzPk.Certificates.PhysicalProfiles

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators ENNReal Distributions
variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem smooth_test_gradient_bounded (D : TopologicalSpace.Opens (E d))
    (φ : TestFunction D ℝ ⊤) : ∃ C : ℝ, 0 < C ∧ ∀ x, ‖gradient (φ : E d → ℝ) x‖ ≤ C := by
  have hC1 : ContDiff ℝ 1 (φ : E d → ℝ) := φ.contDiff.of_le (by simp)
  have hg : Continuous (gradient (φ : E d → ℝ)) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
      (hC1.continuous_fderiv (by norm_num))
  obtain ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0+1,by positivity,?_⟩
  intro x
  by_cases hx : x ∈ tsupport (φ : E d → ℝ)
  · exact (hC x hx).trans (by linarith [le_max_left C 0])
  · simp only [gradient,fderiv_of_notMem_tsupport ℝ hx,map_zero,norm_zero]
    positivity

/-- Disjoint supports prevent a factor equal to the number of profiles.
This applies to all signed coefficients with magnitude at most one. -/
theorem profileSum_gradient_uniform (ψ : ι → E d → ℝ)
    (hψ : ∀ i, Differentiable ℝ (ψ i)) (c : ι → ℝ)
    (hc : ∀ i, |c i| ≤ 1)
    (hdisj : Pairwise (fun i j => Disjoint (tsupport (ψ i)) (tsupport (ψ j))))
    (C : ℝ) (hC : 0 ≤ C) (hgrad : ∀ i x, ‖gradient (ψ i) x‖ ≤ C) :
    ∀ x, ‖gradient (profileSum ψ c) x‖ ≤ C := by
  intro x
  by_cases hx : ∃ i, x ∈ tsupport (ψ i)
  · obtain ⟨i,hi⟩ := hx
    rw [profileSum_gradient_on_active ψ hψ c hdisj hi,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans (hgrad i x)
  · push_neg at hx
    rw [profileSum_gradient_zero_of_inactive ψ hψ c hx,norm_zero]
    exact hC

theorem wordRatio_lower (F : ι → ChildSimilarity d) (τ : ℝ)
    (hτ : 0 ≤ τ) (hlower : ∀ i, τ ≤ (F i).ratio)
    (J : ℕ) (w : Word ι J) : τ^J ≤ wordWeight (fun i => (F i).ratio) w := by
  have h := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin J)))
    (f := fun _ => τ) (g := fun j => (F (w j)).ratio)
    (fun _ _ => hτ) (fun j _ => hlower (w j))
  simpa [wordWeight] using h

theorem wordTransport_gradient_bound (F : ι → ChildSimilarity d)
    (τ C : ℝ) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hlower : ∀ i, τ ≤ (F i).ratio) {f : E d → ℝ}
    (hf : ContDiff ℝ 1 f) (hgrad : ∀ x, ‖gradient f x‖ ≤ C)
    (J : ℕ) (w : Word ι J) :
    ∀ x, ‖gradient (wordTransport F J w f) x‖ ≤ C/τ^J := by
  intro x
  have hr : 0 < wordWeight (fun i => (F i).ratio) w :=
    Finset.prod_pos (fun j _ => (F (w j)).ratioPos)
  rw [wordTransport_gradient_norm F J w hf]
  calc
    _ ≤ (wordWeight (fun i => (F i).ratio) w)⁻¹*C :=
      mul_le_mul_of_nonneg_left (hgrad _) (inv_nonneg.mpr hr.le)
    _ = C/wordWeight (fun i => (F i).ratio) w := by ring
    _ ≤ C/τ^J := div_le_div_of_nonneg_left hC (pow_pos hτ J)
      (wordRatio_lower F τ hτ.le hlower J w)

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)

/-- Every copy is an actual smooth compactly supported test in the fixed
outer open patch, including generation zero. -/
def wordProfile (φ : TestFunction G.parent ℝ ⊤) (J : ℕ)
    (w : Word (Fin G.count) J) : TestFunction G.outer ℝ ⊤ :=
  ⟨wordTransport G.child J w (φ : E d → ℝ),
    wordTransport_contDiff G.child J w φ.contDiff,
    wordTransport_hasCompactSupport G.child J w φ.hasCompactSupport,
    (wordTransport_tsupport_subset G.child J w φ.hasCompactSupport).trans
      (((image_mono (φ.tsupport_subset.trans subset_closure)).trans
        (wordMap_image_subset G.child _ G.closedChild_subset J w)).trans G.parentCompactInOuter)⟩

@[simp] theorem wordProfile_at_wordMap (φ : TestFunction G.parent ℝ ⊤)
    (J : ℕ) (w : Word (Fin G.count) J) (x : E d) :
    G.wordProfile φ J w (wordMap G.child J w x) = φ x :=
  wordTransport_at_wordMap G.child J w _ x

theorem wordProfile_support (φ : TestFunction G.parent ℝ ⊤)
    (J : ℕ) (w : Word (Fin G.count) J) :
    tsupport (G.wordProfile φ J w : E d → ℝ) ⊆
      wordMap G.child J w '' closure (G.parent : Set (E d)) :=
  (wordTransport_tsupport_subset G.child J w φ.hasCompactSupport).trans
    (image_mono (φ.tsupport_subset.trans subset_closure))

theorem wordProfile_disjoint (φ : TestFunction G.parent ℝ ⊤) (J : ℕ) :
    Pairwise (fun w v : Word (Fin G.count) J =>
      Disjoint (tsupport (G.wordProfile φ J w : E d → ℝ))
        (tsupport (G.wordProfile φ J v : E d → ℝ))) := by
  intro w v h
  exact (G.word_closed_disjoint J h).mono (G.wordProfile_support φ J w) (G.wordProfile_support φ J v)

theorem wordProfile_nonnegUnit (φ : TestFunction G.parent ℝ ⊤)
    (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) (J : ℕ) (w : Word (Fin G.count) J) (x : E d) :
    0 ≤ G.wordProfile φ J w x ∧ G.wordProfile φ J w x ≤ 1 :=
  hφ (wordInvMap G.child J w x)

theorem wordProfile_attains (φ : TestFunction G.parent ℝ ⊤)
    (hφ : ∃ x, φ x = 1) (J : ℕ) (w : Word (Fin G.count) J) :
    ∃ x, G.wordProfile φ J w x = 1 := by
  obtain ⟨x,hx⟩ := hφ
  exact ⟨wordMap G.child J w x,(G.wordProfile_at_wordMap φ J w x).trans hx⟩

theorem copiedProfile_gradient_bound (φ : TestFunction G.parent ℝ ⊤)
    (τ C : ℝ) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hlower : ∀ i, τ ≤ (G.child i).ratio)
    (hgrad : ∀ x, ‖gradient (φ : E d → ℝ) x‖ ≤ C)
    (β : Fin G.count → ℝ) (hβ : ∀ i, |β i| ≤ 1) (J : ℕ) :
    ∀ x, ‖gradient (profileTestLinear G.outer (G.wordProfile φ J) (wordWeight β) : E d → ℝ) x‖ ≤
      C/τ^J := by
  have hfun : (profileTestLinear G.outer (G.wordProfile φ J) (wordWeight β) : E d → ℝ) =
      profileSum (fun w => (G.wordProfile φ J w : E d → ℝ)) (wordWeight β) := by
    funext x
    exact profileTestLinear_apply G.outer _ _ x
  rw [hfun]
  apply profileSum_gradient_uniform _
    (fun w => (G.wordProfile φ J w).contDiff.differentiable (by simp)) _
    (fun w => wordWeight_abs_le_one β hβ w) (G.wordProfile_disjoint φ J)
    (C/τ^J) (div_nonneg hC (pow_nonneg hτ.le J))
  intro w x
  exact wordTransport_gradient_bound G.child τ C hτ hC hlower
    (φ.contDiff.of_le (by simp)) hgrad J w x

end PhysicalFrameGeometry

/-- Convert a proved pointwise smooth-gradient budget to the genuine
essential weak-gradient quantity in CanonicalHostInput. -/
theorem test_gradient_essential_bound (D : TopologicalSpace.Opens (E d))
    (φ : TestFunction D ℝ ⊤) (C : ℝ) (hC : 0 ≤ C)
    (hgrad : ∀ x, ‖gradient (φ : E d → ℝ) x‖ ≤ C) :
    eLpNorm (H01_gradient D (H01_test D φ) : E d → E d) ∞
        (volume.restrict (D : Set (E d))) ≠ ⊤ ∧
      (eLpNorm (H01_gradient D (H01_test D φ) : E d → E d) ∞
        (volume.restrict (D : Set (E d)))).toReal ≤ C := by
  let N := eLpNorm (H01_gradient D (H01_test D φ) : E d → E d) ∞
    (volume.restrict (D : Set (E d)))
  have ha : ∀ᵐ x ∂(volume.restrict (D : Set (E d))),
      ‖H01_gradient D (H01_test D φ) x‖ ≤ C := by
    have he := (testPairLinear_gradient_ae D φ).filter_mono (ae_mono (Measure.restrict_le_self (s := (D : Set (E d)))))
    filter_upwards [he] with x hx
    change ‖(testPairLinear D φ).2 x‖ ≤ C
    rw [hx]
    exact hgrad x
  have hn : N ≤ ENNReal.ofReal C := by
    dsimp [N]
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound ha
  have hnt : N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hn
  refine ⟨hnt,?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq (ENNReal.toReal_ofReal hC)

/-- The cap depth may exceed the source generation. The actual slope
and intercept are retained when expressing the budget as C/h. -/
theorem gradient_budget_at_deeper_depth (τ C : ℝ) (hτ : 0 < τ) (hτone : τ ≤ 1)
    (hC : 0 ≤ C) (J D : ℕ) (hJD : J ≤ D) : C/τ^J ≤ C/τ^D := by
  exact div_le_div_of_nonneg_left hC (pow_pos hτ D)
    (pow_le_pow_of_le_one hτ.le hτone hJD)

end RitzPk
