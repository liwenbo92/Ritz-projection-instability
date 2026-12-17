import RitzPk.Certificates.CopiedGradient
import RitzPk.Certificates.CanonicalSchedule
import RitzPk.Geometry.FinitePhysicalCore

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators ENNReal Distributions
variable {d : ℕ} {ι : Type*} [Fintype ι]

theorem test_gradient_energy_integral (D : TopologicalSpace.Opens (E d))
    (φ : TestFunction D ℝ ⊤) :
    ‖H01_gradient D (H01_test D φ)‖^2 =
      ∫ x : E d, inner ℝ (gradient (φ : E d → ℝ) x) (gradient (φ : E d → ℝ) x) := by
  rw [← H01_dirichlet_self_eq_norm_gradient_sq,H01_dirichlet_eq_integral]
  apply integral_congr_ae
  filter_upwards [testPairLinear_gradient_ae D φ] with x hx
  change inner ℝ ((testPairLinear D φ).2 x) ((testPairLinear D φ).2 x) = _
  rw [hx]

/-- Disjoint topological supports give genuine H01 energy orthogonality,
including points on the support boundaries. -/
theorem test_dirichlet_disjoint (D : TopologicalSpace.Opens (E d))
    (φ ψ : TestFunction D ℝ ⊤)
    (h : Disjoint (tsupport (φ : E d → ℝ)) (tsupport (ψ : E d → ℝ))) :
    H01_dirichlet D (H01_test D φ) (H01_test D ψ) = 0 := by
  rw [H01_dirichlet_eq_integral]
  apply integral_eq_zero_of_ae
  filter_upwards [testPairLinear_gradient_ae D φ,testPairLinear_gradient_ae D ψ] with x hx hy
  change inner ℝ ((testPairLinear D φ).2 x) ((testPairLinear D ψ).2 x) = 0
  rw [hx,hy]
  by_cases hp : x ∈ tsupport (φ : E d → ℝ)
  · have hq : x ∉ tsupport (ψ : E d → ℝ) := fun hq => Set.disjoint_left.mp h hp hq
    simp only [gradient,fderiv_of_notMem_tsupport ℝ hq,map_zero,inner_zero_right]
  · simp only [gradient,fderiv_of_notMem_tsupport ℝ hp,map_zero,inner_zero_left]

/-- Exact diagonal energy of the signed sum, not just a triangle bound
whose constant grows with the number of copied profiles. -/
theorem profileTest_energy_disjoint (D : TopologicalSpace.Opens (E d))
    (ψ : ι → TestFunction D ℝ ⊤) (c : ι → ℝ)
    (hdisj : Pairwise (fun i j => Disjoint (tsupport (ψ i : E d → ℝ))
      (tsupport (ψ j : E d → ℝ)))) :
    ‖H01_gradient D (H01_test D (profileTestLinear D ψ c))‖^2 =
      ∑ i, (c i)^2 * ‖H01_gradient D (H01_test D (ψ i))‖^2 := by
  classical
  have he : H01_gradient D (H01_test D (profileTestLinear D ψ c)) =
      ∑ i, c i • H01_gradient D (H01_test D (ψ i)) := by
    change H01_gradient D (testInH01Linear D (∑ i, c i • ψ i)) = _
    simp only [map_sum,map_smul]; rfl
  rw [he,← real_inner_self_eq_norm_sq]
  simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq]
    ring
  · intro j hj hji
    have ho := test_dirichlet_disjoint D (ψ i) (ψ j) (hdisj (Ne.symm hji))
    change inner ℝ (H01_gradient D (H01_test D (ψ i)))
      (H01_gradient D (H01_test D (ψ j))) = 0 at ho
    rw [real_inner_comm,ho]
    ring
  · simp

theorem wordTransport_integral_energy (hd : 2 ≤ d) (F : ι → ChildSimilarity d)
    (J : ℕ) (w : Word ι J) {f g : E d → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    (∫ x : E d, inner ℝ (gradient (wordTransport F J w f) x)
      (gradient (wordTransport F J w g) x)) =
      wordWeight (fun i => (F i).ratio^(d-2)) w *
        ∫ x : E d, inner ℝ (gradient f x) (gradient g x) := by
  induction J with
  | zero => simp [wordTransport,wordInvMap,wordWeight] <;> rfl
  | succ J ih =>
    rw [wordTransport_succ,wordTransport_succ,
      similarityTransport_integral_energy hd _ _ (F (w 0)).ratioPos
        (wordTransport_contDiff_one F J _ hf) (wordTransport_contDiff_one F J _ hg),
      ih,wordWeight_cons,mul_assoc]

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)

def copiedEnergyBase (β : Fin G.count → ℝ) : ℝ :=
  ∑ i, (G.child i).ratio^(d-2)*(β i)^2

theorem copiedEnergyBase_nonneg (β : Fin G.count → ℝ) : 0 ≤ G.copiedEnergyBase β :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (pow_nonneg (G.child i).ratioPos.le _) (sq_nonneg _))

def copiedNormBase (β : Fin G.count → ℝ) : ℝ := Real.sqrt (G.copiedEnergyBase β)

theorem copiedNormBase_sq (β : Fin G.count → ℝ) :
    (G.copiedNormBase β)^2 = G.copiedEnergyBase β :=
  Real.sq_sqrt (G.copiedEnergyBase_nonneg β)

theorem wordProfile_energy (hd : 2 ≤ d) (φ : TestFunction G.parent ℝ ⊤)
    (J : ℕ) (w : Word (Fin G.count) J) :
    ‖H01_gradient G.outer (H01_test G.outer (G.wordProfile φ J w))‖^2 =
      wordWeight (fun i => (G.child i).ratio^(d-2)) w *
        ‖H01_gradient G.parent (H01_test G.parent φ)‖^2 := by
  rw [test_gradient_energy_integral G.outer (G.wordProfile φ J w),
    test_gradient_energy_integral G.parent φ]
  exact wordTransport_integral_energy hd G.child J w
    (φ.contDiff.of_le (by simp)) (φ.contDiff.of_le (by simp))

theorem copiedProfile_energy (hd : 2 ≤ d) (φ : TestFunction G.parent ℝ ⊤)
    (β : Fin G.count → ℝ) (J : ℕ) :
    ‖H01_gradient G.outer
      (H01_test G.outer (profileTestLinear G.outer (G.wordProfile φ J) (wordWeight β)))‖^2 =
        ‖H01_gradient G.parent (H01_test G.parent φ)‖^2*(G.copiedEnergyBase β)^J := by
  rw [profileTest_energy_disjoint G.outer _ _ (G.wordProfile_disjoint φ J)]
  simp_rw [G.wordProfile_energy hd φ J]
  calc
    _ = ‖H01_gradient G.parent (H01_test G.parent φ)‖^2 *
        ∑ w : Word (Fin G.count) J,
          wordWeight (fun i => (G.child i).ratio^(d-2)) w*(wordWeight β w)^2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      ring
    _ = _ := by rw [explicitWord_energy]; rfl

theorem copiedProfile_norm (hd : 2 ≤ d) (φ : TestFunction G.parent ℝ ⊤)
    (β : Fin G.count → ℝ) (J : ℕ) :
    ‖H01_gradient G.outer
      (H01_test G.outer (profileTestLinear G.outer (G.wordProfile φ J) (wordWeight β)))‖ =
        ‖H01_gradient G.parent (H01_test G.parent φ)‖*(G.copiedNormBase β)^J := by
  have he := G.copiedProfile_energy hd φ β J
  have hs : (‖H01_gradient G.parent (H01_test G.parent φ)‖*(G.copiedNormBase β)^J)^2 =
      ‖H01_gradient G.parent (H01_test G.parent φ)‖^2*(G.copiedEnergyBase β)^J := by
    rw [mul_pow,← pow_mul,Nat.mul_comm J 2,pow_mul,G.copiedNormBase_sq]
  have hp : 0 ≤ ‖H01_gradient G.parent (H01_test G.parent φ)‖*(G.copiedNormBase β)^J := by
    exact mul_nonneg (norm_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) J)
  nlinarith [norm_nonneg (H01_gradient G.outer
    (H01_test G.outer (profileTestLinear G.outer (G.wordProfile φ J) (wordWeight β))))]

/-- One concrete source producer for the actual completed affine stage.
Its existence does not depend on an assumed copied energy envelope. The
same profiles are used at every terminal depth; J<D is needed only by the
separate stationary detector-pairing theorem. -/
def copiedGeneration (hd : 2 ≤ d) (k D : ℕ)
    (φ : TestFunction G.parent ℝ ⊤) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1)
    (hattain : ∃ x, φ x = 1) (β : Fin G.count → ℝ) (J : ℕ) :
    CopiedGeneration (affineTrialStage G.outer G.outerBounded k (G.completedMesh D))
      (closure (G.parent : Set (E d))) β J (G.copiedNormBase β)
      ‖H01_gradient G.parent (H01_test G.parent φ)‖ where
  profiles := G.wordProfile φ J
  nonnegUnit := G.wordProfile_nonnegUnit φ hφ J
  attains := G.wordProfile_attains φ hattain J
  disjoint := G.wordProfile_disjoint φ J
  support w := (G.wordProfile_support φ J w).trans
    (wordMap_image_subset G.child _ G.closedChild_subset J w)
  energy := (G.copiedProfile_norm hd φ β J).le

end PhysicalFrameGeometry
end RitzPk
