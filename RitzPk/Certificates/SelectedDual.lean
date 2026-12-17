import RitzPk.Certificates.Calibration
import RitzPk.Certificates.FreeTreeReaction

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped BigOperators ENNReal Distributions
variable {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]

theorem positive_certificate_of_pair_selected {ι : Type*} [Fintype ι]
    (T : TrialStage d) (K : Set (E d)) (M : Module.End ℝ X) (p : ExpandingPair M)
    (L : X →ₗ[ℝ] ℝ) (hL : 0 < (L p.x)^2+(L p.y)^2) (J : ℕ)
    (ψ : ι → TestFunction T.D ℝ ⊤) (c : ι → ℝ) (hc : ∀ i, |c i| ≤ 1)
    (i₀ : ι) (hc₀ : |c i₀| = 1) (hunit : ∀ i, ∃ x, ψ i x = 1)
    (hb : ∀ i x, 0 ≤ ψ i x ∧ ψ i x ≤ 1)
    (hdisj : Pairwise (fun i j => Disjoint (tsupport (ψ i : E d → ℝ)) (tsupport (ψ j : E d → ℝ))))
    (hsupport : ∀ i, tsupport (ψ i : E d → ℝ) ⊆ K)
    (z : X → T.V) (v : X → H01 T.D) (C : ℝ)
    (hpair : ∀ g, g = p.x ∨ g = p.y → H01_dirichlet T.D (H01_test T.D (profileTestLinear T.D ψ c)) (v g) = L ((M^J) g))
    (herr : ∀ g, g = p.x ∨ g = p.y →
      |H01_dirichlet T.D (H01_test T.D (profileTestLinear T.D ψ c)) (v g)-
        H01_dirichlet T.D (H01_test T.D (profileTestLinear T.D ψ c)) (z g)| ≤
        Real.sqrt ((L p.x)^2+(L p.y)^2)*p.gain^J/4)
    (hreact : ∀ g, g = p.x ∨ g = p.y → ∀ u : T.V,
      |H01_dirichlet T.D u (z g)| ≤ C*(physicalEssentialSup T.D u).toReal) :
    ∃ g : X, (g = p.x ∨ g = p.y) ∧
      ∃ P : PositiveStageCertificate T K (Real.sqrt ((L p.x)^2+(L p.y)^2)*p.gain^J/12) C,
        P.dual = z g ∧
        ∀ x, ‖gradient (P.input : E d → ℝ) x‖ ≤
          ‖gradient (profileTestLinear T.D ψ c : E d → ℝ) x‖ := by
  obtain ⟨g,hg,hlarge⟩ := p.realTest_large L hL J
  have hsig := herr g hg
  rw [hpair g hg] at hsig
  have htri : |L ((M^J) g)| ≤ |L ((M^J) g)-H01_dirichlet T.D (H01_test T.D (profileTestLinear T.D ψ c)) (z g)|+
      |H01_dirichlet T.D (H01_test T.D (profileTestLinear T.D ψ c)) (z g)| := by
    calc
      _ = |(L ((M^J) g)-H01_dirichlet T.D (H01_test T.D (profileTestLinear T.D ψ c)) (z g))+
            H01_dirichlet T.D (H01_test T.D (profileTestLinear T.D ψ c)) (z g)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  obtain ⟨w,hn,hun,hgrad,hsup,hsignal⟩ := physicalProfile_positive T.D ψ (z g) c hc i₀ hc₀ hunit hb hdisj
  refine ⟨g,hg,⟨w,hsup.trans (iUnion_subset hsupport),hn,hun,z g,?_,hreact g hg⟩,rfl,hgrad⟩
  linarith

namespace PositiveStageCertificate
variable {T : TrialStage d} {K : Set (E d)} {s C : ℝ}

/-- The exact signed scaling, exposed rather than hidden by an
existential choice of a new unrelated dual. -/
def calibrationFactor (P : PositiveStageCertificate T K s C) : ℝ :=
  s / H01_dirichlet T.D (H01_test T.D P.input) P.dual

theorem calibrationFactor_abs_le_one (P : PositiveStageCertificate T K s C)
    (hs : 0 < s) : |P.calibrationFactor| ≤ 1 := by
  have ha : 0 < |H01_dirichlet T.D (H01_test T.D P.input) P.dual| :=
    hs.trans_le P.signal_bound
  rw [calibrationFactor,abs_div,abs_of_pos hs]
  exact (div_le_one ha).mpr P.signal_bound

theorem calibrated_signal (P : PositiveStageCertificate T K s C) (hs : 0 < s) :
    H01_dirichlet T.D (H01_test T.D P.input)
      (P.calibrationFactor • (P.dual : H01 T.D)) = s := by
  have ha : H01_dirichlet T.D (H01_test T.D P.input) P.dual ≠ 0 :=
    abs_pos.mp (hs.trans_le P.signal_bound)
  change inner ℝ (H01_gradient T.D (H01_test T.D P.input))
    (H01_gradient T.D (P.calibrationFactor • (P.dual : H01 T.D))) = s
  rw [map_smul,real_inner_smul_right]
  change P.calibrationFactor * H01_dirichlet T.D (H01_test T.D P.input) P.dual = s
  unfold calibrationFactor
  exact div_mul_cancel₀ _ ha

theorem calibrated_gradient_norm_le (P : PositiveStageCertificate T K s C) (hs : 0 < s) :
    ‖H01_gradient T.D (P.calibrationFactor • (P.dual : H01 T.D))‖ ≤
      ‖H01_gradient T.D P.dual‖ := by
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (P.calibrationFactor_abs_le_one hs)

/-- Every separately established free-field functional bound is
preserved by the SAME signed calibration used by the signal. -/
theorem calibrated_linear_bound (P : PositiveStageCertificate T K s C) (hs : 0 < s)
    (A : T.V →ₗ[ℝ] ℝ) (B : ℝ) (hA : |A P.dual| ≤ B) :
    |A (P.calibrationFactor • P.dual)| ≤ B := by
  rw [map_smul,smul_eq_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (P.calibrationFactor_abs_le_one hs)).trans hA

/-- An already identified selected real dual remains that literal
linear image after calibration, so reaction and energy consumers can use
one common witness. -/
theorem calibrated_selected_image (P : PositiveStageCertificate T K s C)
    {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (R : T.V →ₗ[ℝ] Y) (z : X →ₗ[ℝ] Y) (g : X)
    (h : R P.dual = z g) :
    R (P.calibrationFactor • P.dual) = P.calibrationFactor • z g := by
  rw [map_smul,h]

end PositiveStageCertificate

/-- The original complete free-probe bound survives an arbitrary signed
factor of magnitude at most one. There is no outer trace condition on p. -/
theorem free_matched_reaction_smul {τ : Type*} [Fintype τ]
    {degree : τ → ℕ} {cells : τ → Set (E d)}
    (z : matchedLocalPk degree cells) (C t : ℝ) (ht : |t| ≤ 1)
    (h : ∀ p : matchedLocalPk degree cells, ∀ M : ℝ, 0 ≤ M →
      (∀ i x, x ∈ cells i → |(p.val i).val x| ≤ M) → |matchedEnergy p z| ≤ C*M) :
    ∀ p : matchedLocalPk degree cells, ∀ M : ℝ, 0 ≤ M →
      (∀ i x, x ∈ cells i → |(p.val i).val x| ≤ M) →
        |matchedEnergy p (t • z)| ≤ C*M := by
  intro p M hM hp
  rw [matchedEnergy_symm p (t • z),matchedEnergy_smul_left,
    matchedEnergy_symm z p,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (h p M hM hp)

end RitzPk
