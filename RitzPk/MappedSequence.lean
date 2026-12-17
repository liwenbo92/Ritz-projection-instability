import RitzPk.Completion.Public.FixedRealizations
import RitzPk.LogCounterexample

/-!
# The strong conclusion on an exact mapped domain

We unwrap the stage domain and operator. The test, full mapped space,
Dirichlet form, projection and error are all on the same open set.
The structure can be used with any realization or mesh transport
that already supplies a mapped physical family.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter Completion
open scoped ENNReal Distributions Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {C : StructuralConstants d Ω} {ell Λ ν : ℝ}

abbrev mappedRitz (hd : 2 ≤ d) (k : ℕ) (M : MappedMesh Ω) : H01 Ω →L[ℝ] H01 Ω :=
  fullMappedPRitz Ω (fun _ => k) M.T M.ae_cover hd M.bounded

theorem mappedRitz_variational (hd : 2 ≤ d) (k : ℕ) (M : MappedMesh Ω) (u : H01 Ω) :
    mappedRitz hd k M u ∈ fullMappedP Ω (fun _ => k) M.T ∧
    ∀ v : fullMappedP Ω (fun _ => k) M.T,
      H01_dirichlet Ω (mappedRitz hd k M u) v.val = H01_dirichlet Ω u v.val :=
  ⟨fullMappedPRitz_mem Ω _ M.T M.ae_cover hd M.bounded u,
    fullMappedPRitz_variational Ω _ M.T M.ae_cover hd M.bounded u⟩

/-- One sequence works for all powers of the logarithm and all fixed inputs
in the two convergence assertions. Both essential suprema are finite. -/
structure MappedSequence (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    (M : ℕ → MappedMesh Ω) (W : ℕ → TestFunction Ω ℝ ⊤) : Prop where
  sameSource : ∀ J, (W J : E d → ℝ) = (F.source J : E d → ℝ)
  shape : ∀ J, (M J).ShapeBound C.shape
  support : ∀ J, tsupport (W J : E d → ℝ) ⊆ C.support
  nonnegative : ∀ J x, 0 ≤ W J x
  unit : ∀ J, eLpNorm (W J : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d))) = 1
  fine : Tendsto (fun J => (M J).maxDiameter) atTop (𝓝 0)
  positive : ∀ J, 1 ≤ J → 0 < (M J).minDiameter
  grading : ∀ J, 1 ≤ J → Λ * (M J).maxDiameter ^ ν ≤ (M J).minDiameter
  logBound : ∀ J, 1 ≤ J →
    1 + |Real.log ((M J).minDiameter / ell)| ≤ F.logConstant * (1 + (J : ℝ))
  finite : ∀ J, let u := H01_test Ω (W J)
                let v := mappedRitz hd k (M J) u
                physicalEssentialSup Ω v ≠ ⊤ ∧ physicalEssentialSup Ω (u - v) ≠ ⊤
  growth : ∀ J, 1 ≤ J → C.signal * C.growth ^ J ≤
    (physicalEssentialSup Ω (mappedRitz hd k (M J) (H01_test Ω (W J)))).toReal
  energy : 3 ≤ d → ∀ J, 1 ≤ J →
    ‖H01_gradient Ω (H01_test Ω (W J))‖ ≤ C.sourceEnergy * (1/2 : ℝ)^J
  projection : ∀ p : ℝ, Tendsto (fun J =>
    (physicalEssentialSup Ω (mappedRitz hd k (M J) (H01_test Ω (W J)))).toReal /
    (1 + |Real.log ((M J).minDiameter / ell)|) ^ p) atTop atTop
  error : ∀ p : ℝ, Tendsto (fun J =>
    let u := H01_test Ω (W J)
    (physicalEssentialSup Ω (u - mappedRitz hd k (M J) u)).toReal /
    (1 + |Real.log ((M J).minDiameter / ell)|) ^ p) atTop atTop
  approximation : ∀ u : H01 Ω, ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop,
    ∃ v : fullMappedP Ω (fun _ => k) (M J).T, ‖u - v.val‖ < ε
  gradientConvergence : ∀ u : H01 Ω, Tendsto (fun J =>
    ‖H01_gradient Ω (u - mappedRitz hd k (M J) u)‖) atTop (𝓝 0)
  H01Convergence : ∀ u : H01 Ω, Tendsto (fun J =>
    ‖u - mappedRitz hd k (M J) u‖) atTop (𝓝 0)

private theorem mappedStage_view (hd : 2 ≤ d) (S : PhysicalStage d k) (hin : S.trial.D ≤ Ω)
    (M : MappedMesh Ω) (he : S = .mapped Ω M) (w : TestFunction S.trial.D ℝ ⊤)
    (κ : ℝ) (hb : S.ShapeBound κ) :
    ∃ W : TestFunction Ω ℝ ⊤,
      M.ShapeBound κ ∧ M.maxDiameter = S.maximum ∧ M.minDiameter = S.minimum ∧
      (W : E d → ℝ) = (w : E d → ℝ) ∧
      eLpNorm (W : E d → ℝ) ∞ (volume.restrict (Ω : Set (E d))) = S.sourceNorm w ∧
      ‖H01_gradient Ω (H01_test Ω W)‖ = ‖H01_gradient S.trial.D (H01_test _ w)‖ ∧
      physicalEssentialSup Ω (mappedRitz hd k M (H01_test Ω W)) = S.output hd w ∧
      physicalEssentialSup Ω (H01_test Ω W - mappedRitz hd k M (H01_test Ω W)) =
        physicalEssentialSup S.trial.D (H01_test _ w - S.trial.ritz hd (H01_test _ w)) ∧
      mappedRitz hd k M = S.ambientOperator Ω hin hd ∧
      fullMappedP Ω (fun _ => k) M.T = S.ambientSpace Ω hin := by
  subst S
  exact ⟨w,hb,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    (Completion.PersistentFixed.ambientSpace_eq_of_mapped hin M rfl).symm⟩

set_option maxHeartbeats 1000000 in
theorem explicit_of_mapped (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    (M : ℕ → MappedMesh Ω) (hs : ∀ J, F.stage J = .mapped Ω (M J))
    (ha : F.H01Approximation) (hg : F.GradientConverges) (hc : F.H01Converges) :
    ∃ W : ℕ → TestFunction Ω ℝ ⊤, MappedSequence F M W := by
  choose W hshape hmax hmin hval hnorm henergy hout herr hR hV using
    fun J => mappedStage_view hd (F.stage J) (F.inner J) (M J) (hs J)
      (F.source J) C.shape (F.shape J)
  refine ⟨W,hval,hshape,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro J
    rw [hval J]
    exact F.sourceSupport J
  · exact fun J x => (congrFun (hval J) x).symm ▸ F.positive_source J x
  · exact fun J => (hnorm J).trans (F.sourceUnit J)
  · simpa only [hmax] using F.maximumTendsToZero
  · intro J hJ
    rw [hmin]
    exact F.minimumPos J hJ
  · intro J hJ
    rw [hmin,hmax]
    exact F.grading J hJ
  · intro J hJ
    rw [hmin]
    exact F.linearLog J hJ
  · intro J
    have hu : physicalEssentialSup Ω (H01_test Ω (W J)) = 1 := by
      have hw : (H01_value Ω (H01_test Ω (W J)) : E d → ℝ) =ᵐ[volume] W J :=
        testPairLinear_value_ae Ω (W J)
      exact (eLpNorm_congr_ae (hw.filter_mono (ae_mono Measure.restrict_le_self))).trans
        ((hnorm J).trans (F.sourceUnit J))
    have hv := (hout J).trans_ne (F.finite_output J)
    exact ⟨hv,(unit_error_lower _ _ hu hv).1⟩
  · intro J hJ
    rw [hout]
    exact F.growth J hJ
  · intro hd' J hJ
    rw [henergy]
    exact F.energy hd' J hJ
  · intro p
    simp only [hout,hmin]
    exact F.all_real_log_powers p
  · intro p
    simp only [herr,hmin]
    exact error_all_real_log_powers F p
  · intro u ε hε
    filter_upwards [ha u ε hε] with J hJ
    rw [hV]
    exact hJ
  · intro u
    simp only [hR]
    exact hg u
  · intro u
    simp only [hR]
    exact hc u

/-- The full mapped theorem with unchanged initial charts, successive
reference subdivisions and an explicit sequence of smooth inputs. -/
theorem strongInstabilityMapped (hd : 2 ≤ d) (R : FixedRealization Ω)
    (hne : (Ω : Set (E d)).Nonempty) (k : ℕ) (hk : 1 ≤ k)
    (ell : ℝ) (hell : 0 < ell) :
    ∃ C : StructuralConstants d Ω, ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (X : Public.FixedFamilyExtras R k hd C ell Λ ν F) (W : ℕ → TestFunction Ω ℝ ⊤),
        MappedSequence F X.mesh W := by
  obtain ⟨C,hC⟩ := Public.G02 hd R hne k hk ell hell
  refine ⟨C,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,⟨X⟩⟩ := hC Λ ν hΛ hν
  exact ⟨F,X,explicit_of_mapped F X.mesh X.stage X.approximation X.gradientConvergence X.H01Convergence⟩

end RitzPk
