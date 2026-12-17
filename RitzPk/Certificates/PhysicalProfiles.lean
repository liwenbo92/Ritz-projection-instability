import RitzPk.Certificates.PositiveProfiles
import RitzPk.Certificates.StageFinish
import RitzMain.Realization.AffineNodalEssentialSup

/-! Real smooth copied profiles as actual TestFunction values. P35's
coefficient proof now connects to the physical Dirichlet functional,
and pointwise unit attainment gives the genuine essential norm.
No existence of the disjoint copies or detector is assumed implicitly. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators ENNReal Distributions
variable {d : ℕ} {ι : Type*} [Fintype ι]

def testInH01Linear (D : TopologicalSpace.Opens (E d)) : TestFunction D ℝ ⊤ →ₗ[ℝ] H01 D where
  toFun := H01_test D
  map_add' x y := Subtype.ext ((testPairLinear D).map_add x y)
  map_smul' r x := Subtype.ext ((testPairLinear D).map_smul r x)

def profileTestLinear (D : TopologicalSpace.Opens (E d)) (ψ : ι → TestFunction D ℝ ⊤) :
    (ι → ℝ) →ₗ[ℝ] TestFunction D ℝ ⊤ where
  toFun c := ∑ i, c i • ψ i
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r a := by simp [Finset.smul_sum,smul_smul,smul_eq_mul]

theorem profileTestLinear_apply (D : TopologicalSpace.Opens (E d)) (ψ : ι → TestFunction D ℝ ⊤)
    (c : ι → ℝ) (x : E d) : profileTestLinear D ψ c x = profileSum (fun i => (ψ i : E d → ℝ)) c x := by
  simp [profileTestLinear,profileSum,Finset.sum_apply,smul_eq_mul]

def testDirichletLinear (D : TopologicalSpace.Opens (E d)) (z : H01 D) : TestFunction D ℝ ⊤ →ₗ[ℝ] ℝ where
  toFun w := H01_dirichlet D (H01_test D w) z
  map_add' u v := by
    change inner ℝ (H01_gradient D (testInH01Linear D (u+v))) (H01_gradient D z) = _
    rw [map_add,map_add,inner_add_left]; rfl
  map_smul' r u := by
    change inner ℝ (H01_gradient D (testInH01Linear D (r • u))) (H01_gradient D z) = _
    rw [map_smul,map_smul,real_inner_smul_left]; rfl

/-- Pointwise unit attainment on the actual open domain is sufficient
for exact essential unit norm in every dimension. No point evaluation
of an arbitrary H01 representative occurs. -/
theorem smooth_unit_essential (D : TopologicalSpace.Opens (E d)) (w : TestFunction D ℝ ⊤)
    (h : ∀ x, |w x| ≤ 1) (hunit : ∃ x, |w x| = 1) :
    eLpNorm (w : E d → ℝ) ∞ (volume.restrict (D : Set (E d))) = 1 := by
  let μ := volume.restrict (D : Set (E d))
  let N := eLpNorm (w : E d → ℝ) ∞ μ
  have hu : N ≤ 1 := by
    dsimp [N]; rw [eLpNorm_exponent_top]
    simpa only [ENNReal.ofReal_one] using
      (eLpNormEssSup_le_of_ae_bound (f := (w : E d → ℝ)) (μ := μ)
        (C := (1:ℝ)) (Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using h x)))
  have hf : N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hu
  obtain ⟨x,hx⟩ := hunit
  have hxD : x ∈ (D : Set (E d)) := w.tsupport_subset (subset_tsupport _ (by
    intro hz; rw [hz,abs_zero] at hx; norm_num at hx))
  have hb : ∀ᵐ y ∂μ, ‖w y‖ ≤ N.toReal := by
    have hN := enorm_ae_le_eLpNormEssSup (w : E d → ℝ) μ
    rw [← eLpNorm_exponent_top] at hN
    filter_upwards [hN] with y hy
    simpa only [N,toReal_enorm] using (ENNReal.toReal_le_toReal enorm_ne_top hf).mpr hy
  have hx' := continuous_norm_le_on_closure_of_ae_le_on_open (w : E d → ℝ) w.continuous D.isOpen N.toReal
    ((ae_restrict_iff' D.isOpen.measurableSet).mp hb) (subset_closure hxD)
  rw [Real.norm_eq_abs,hx] at hx'
  exact le_antisymm hu (by simpa only using! (ENNReal.toReal_le_toReal ENNReal.one_ne_top hf).mp hx')

/-- Physical positive-source selection for any one genuine dual, with
both unit candidates and their derivative budgets retained. The selected
dual can be chosen first by the real eigenpair test; no complex-valued
physical source or artificial common phase is required. -/
theorem physicalProfile_positive (D : TopologicalSpace.Opens (E d)) (ψ : ι → TestFunction D ℝ ⊤)
    (z : H01 D) (c : ι → ℝ) (hc : ∀ i, |c i| ≤ 1) (i₀ : ι) (hc₀ : |c i₀| = 1)
    (hunit : ∀ i, ∃ x, ψ i x = 1) (hb : ∀ i x, 0 ≤ ψ i x ∧ ψ i x ≤ 1)
    (hdisj : Pairwise (fun i j => Disjoint (tsupport (ψ i : E d → ℝ)) (tsupport (ψ j : E d → ℝ)))) :
    ∃ w : TestFunction D ℝ ⊤, (∀ x, 0 ≤ w x) ∧
      eLpNorm (w : E d → ℝ) ∞ (volume.restrict (D : Set (E d))) = 1 ∧
      (∀ x, ‖gradient (w : E d → ℝ) x‖ ≤ ‖gradient (profileTestLinear D ψ c : E d → ℝ) x‖) ∧
      tsupport (w : E d → ℝ) ⊆ ⋃ i, tsupport (ψ i : E d → ℝ) ∧
      |H01_dirichlet D (H01_test D (profileTestLinear D ψ c)) z|/3 ≤ |H01_dirichlet D (H01_test D w) z| := by
  classical
  let A := (testDirichletLinear D z).comp (profileTestLinear D ψ)
  let f := fun i => (ψ i : E d → ℝ)
  obtain ⟨a,b,ha,hb',hua,hub,_,hgrad,hsig⟩ := positiveProfile_two_candidates A f (fun i => (ψ i).contDiff)
    hunit hb hdisj c hc i₀ hc₀
  have hfun (q : ι → ℝ) : (profileTestLinear D ψ q : E d → ℝ) = profileSum f q :=
    funext (profileTestLinear_apply D ψ q)
  have hsup (q : ι → ℝ) : tsupport (profileTestLinear D ψ q : E d → ℝ) ⊆ ⋃ i, tsupport (f i) := by
    rw [hfun]
    exact profileSum_tsupport_subset f q (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
      (fun i => Set.subset_iUnion (fun j => tsupport (f j)) i)
  have produce (q : ι → ℝ) (hq : ∀ x, 0 ≤ profileSum f q x ∧ profileSum f q x ≤ 1)
      (hu : ∃ x, profileSum f q x = 1)
      (hg : ∀ x, ‖gradient (profileSum f q) x‖ ≤ ‖gradient (profileSum f c) x‖)
      (hs : ‖A c‖/3 ≤ ‖A q‖) :
      ∃ w : TestFunction D ℝ ⊤, (∀ x, 0 ≤ w x) ∧
        eLpNorm (w : E d → ℝ) ∞ (volume.restrict (D : Set (E d))) = 1 ∧
        (∀ x, ‖gradient (w : E d → ℝ) x‖ ≤ ‖gradient (profileTestLinear D ψ c : E d → ℝ) x‖) ∧
        tsupport (w : E d → ℝ) ⊆ ⋃ i, tsupport (ψ i : E d → ℝ) ∧
        |H01_dirichlet D (H01_test D (profileTestLinear D ψ c)) z|/3 ≤ |H01_dirichlet D (H01_test D w) z| := by
    refine ⟨profileTestLinear D ψ q,?_,?_,?_,hsup q,?_⟩
    · intro x; rw [profileTestLinear_apply]; exact (hq x).1
    · apply smooth_unit_essential
      · intro x; rw [profileTestLinear_apply,abs_of_nonneg (hq x).1]; exact (hq x).2
      · obtain ⟨x,hx⟩ := hu; exact ⟨x,by rw [profileTestLinear_apply,hx,abs_one]⟩
    · rw [hfun q,hfun c]; exact hg
    · simpa only [A,LinearMap.comp_apply,testDirichletLinear,Real.norm_eq_abs] using! hs
  rcases le_total ‖A a‖ ‖A b‖ with h | h
  · exact produce b hb' hub (fun x => (hgrad x).2) (by simpa only [max_eq_right h] using hsig)
  · exact produce a ha hua (fun x => (hgrad x).1) (by simpa only [max_eq_left h] using hsig)
end RitzPk
