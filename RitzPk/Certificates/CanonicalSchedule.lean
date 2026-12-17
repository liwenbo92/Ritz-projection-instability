import RitzPk.Certificates.AmplifierFinish

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped ENNReal Distributions BigOperators
variable {d : ℕ} {H X ι : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype ι]

structure CopiedGeneration (T : TrialStage d) (K : Set (E d))
    (β : ι → ℝ) (J : ℕ) (B E₀ : ℝ) where
  profiles : Word ι J → TestFunction T.D ℝ ⊤
  nonnegUnit : ∀ w x, 0 ≤ profiles w x ∧ profiles w x ≤ 1
  attains : ∀ w, ∃ x, profiles w x = 1
  disjoint : Pairwise (fun w v => Disjoint (tsupport (profiles w : E d → ℝ)) (tsupport (profiles v : E d → ℝ)))
  support : ∀ w, tsupport (profiles w : E d → ℝ) ⊆ K
  energy : ‖H01_gradient T.D (H01_test T.D (profileTestLinear T.D profiles (wordWeight β)))‖ ≤ E₀*B^J

namespace CopiedGeneration
variable {T : TrialStage d} {K : Set (E d)} {β : ι → ℝ} {J : ℕ} {B E₀ : ℝ}
def signed (P : CopiedGeneration T K β J B E₀) : TestFunction T.D ℝ ⊤ := profileTestLinear T.D P.profiles (wordWeight β)
end CopiedGeneration

/-- Depth-indexed physical data; the copied-profile pairing is required
only when the generation is strictly below the terminal depth. The
actual mesh comes from the outer-stage producer, not from the response
matrix alone. -/
structure CanonicalTreeFamily (F : ResponseFrame H X ι) (S : F.FixedResponse)
    (C : RealAction X) (hC : actionPSD C) (β : ι → ℝ) (K : Set (E d))
    (Broot Bcollar B E₀ : ℝ) (L : X →ₗ[ℝ] ℝ) where
  stage : ℕ → TrialStage d
  depth : ∀ D, PhysicalTreeDepth F S C hC D (stage D) Broot Bcollar
  copied : ∀ D J : ℕ, J < D → CopiedGeneration (stage D) K β J B E₀
  stationaryPair : ∀ D J (h : J < D) x,
    H01_dirichlet (stage D).D (H01_test (stage D).D (copied D J h).signed) ((depth D).stationary x) =
      L (((childSum (F.transfer S) (fun i => F.weight i*β i))^J) x)

/-- Select the cap schedule and uniform reaction once, before any J.
Use the positive-cap/whole product terminal Pythagoras estimate; the
sharper P35 constant is not required for the main theorem. -/
theorem canonicalTreeFamily_positive (F : ResponseFrame H X ι) (S : F.FixedResponse)
    (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C) (cCap θ : ℝ)
    (hcCap : 1 ≤ cCap) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x) (hdom : ∀ x, C x x ≤ cCap*S.S x x)
    (β : ι → ℝ) (hβ : ∀ i, |β i| ≤ 1) (i₀ : ι) (hβ₀ : |β i₀| = 1)
    (p : ExpandingPair (childSum (F.transfer S) (fun i => F.weight i*β i)))
    (L : X →ₗ[ℝ] ℝ) (hL : 0 < (L p.x)^2+(L p.y)^2)
    (K : Set (E d)) (Broot Bcollar B E₀ : ℝ) (hBr : 0 ≤ Broot) (hBc : 0 ≤ Bcollar)
    (hB : 0 ≤ B) (hE : 0 ≤ E₀)
    (P : CanonicalTreeFamily F S C hC β K Broot Bcollar B E₀ L) :
    ∃ (b D₀ : ℕ) (reaction : ℝ) (hready : ∀ J, J < 2*(D₀+b*J)),
      1 ≤ b ∧ 1 ≤ D₀ ∧ 0 < reaction ∧
      ∀ J : ℕ, ∃ cert : PositiveStageCertificate (P.stage (2*(D₀+b*J))) K
          (Real.sqrt ((L p.x)^2+(L p.y)^2)*p.gain^J/12) reaction,
        ∀ x, ‖gradient (cert.input : E d → ℝ) x‖ ≤
          ‖gradient ((P.copied (2*(D₀+b*J)) J (hready J)).signed : E d → ℝ) x‖ := by
  let cdet := Real.sqrt ((L p.x)^2+(L p.y)^2)
  let R := S.S p.x p.x+S.S p.y p.y
  have hR : 0 ≤ R := add_nonneg (S.psd _) (S.psd _)
  let Kerror := E₀*Real.sqrt (cCap*R)
  have hKerror : 0 ≤ Kerror := by positivity
  have hdet : 0 < cdet := Real.sqrt_pos.2 hL
  obtain ⟨b,D₀,hb,hD₀,_,_,hsched⟩ := evenCapSchedule_exists θ B p.gain Kerror (cdet/2)
    hθ hθ1 hB (lt_trans zero_lt_one p.gain_gt_one) hKerror (by positivity)
  let Cr := (Broot+Bcollar)*(Real.sqrt (F.upper p.x p.x)+Real.sqrt (F.upper p.y p.y))+1
  have hCr : 0 < Cr := by dsimp [Cr]; positivity
  have hready (J : ℕ) : J < 2*(D₀+b*J) := by
    have h := Nat.mul_le_mul_right J hb
    simp only [one_mul] at h
    omega
  refine ⟨b,D₀,Cr,hready,hb,hD₀,hCr,?_⟩
  intro J
  let D := 2*(D₀+b*J)
  let Q := P.depth D
  let A := P.copied D J (hready J)
  have hdpos : 0 < D := Nat.zero_lt_of_lt (hready J)
  have hSbound (g : X) (hg : g=p.x ∨ g=p.y) : S.S g g ≤ R := by
    rcases hg with rfl | rfl <;> dsimp [R] <;> linarith [S.psd p.x,S.psd p.y]
  have herr (g : X) (hg : g=p.x ∨ g=p.y) :
      |H01_dirichlet (P.stage D).D (H01_test _ A.signed) (Q.stationary g)-
       H01_dirichlet (P.stage D).D (H01_test _ A.signed) (Q.actual g)| ≤ cdet*p.gain^J/4 := by
    have he := Q.physical_difference_bound hs θ cCap hθ.le hθ1.le hcCap hfloor hdom g
    have hp : 0 ≤ cCap*θ^D := mul_nonneg (by linarith) (pow_nonneg hθ.le _)
    have he' := he.trans (mul_le_mul_of_nonneg_left (hSbound g hg) hp)
    have hsq : (Real.sqrt (cCap*R)*θ^(D₀+b*J))^2 = cCap*θ^D*R := by
      rw [mul_pow,Real.sq_sqrt (mul_nonneg (by linarith) hR),← pow_mul]
      dsimp [D]; rw [Nat.mul_comm 2]; ring
    have hn : ‖H01_gradient (P.stage D).D (Q.stationary g-(Q.actual g : H01 (P.stage D).D))‖ ≤
      Real.sqrt (cCap*R)*θ^(D₀+b*J) := by
      rw [← hsq] at he'
      nlinarith [norm_nonneg (H01_gradient (P.stage D).D (Q.stationary g-(Q.actual g : H01 (P.stage D).D))),
        mul_nonneg (Real.sqrt_nonneg (cCap*R)) (pow_nonneg hθ.le (D₀+b*J))]
    have hsig := Q.signal_error (H01_test _ A.signed) g
    have hbnd := mul_le_mul A.energy hn (norm_nonneg _) (mul_nonneg hE (pow_nonneg hB J))
    have hs' := hsched J
    dsimp [Kerror] at hs'
    linarith [hsig.trans hbnd, show E₀*B^J*(Real.sqrt (cCap*R)*θ^(D₀+b*J)) =
      E₀*Real.sqrt (cCap*R)*θ^(D₀+b*J)*B^J by ring]
  have hreaction (g : X) (hg : g=p.x ∨ g=p.y) (u : (P.stage D).V) :
      |H01_dirichlet (P.stage D).D u (Q.actual g)| ≤ Cr*(physicalEssentialSup (P.stage D).D u).toReal := by
    have hr := Q.allProbe_bound hs hdpos hBr g u
    have hcoeff : (Broot+Bcollar)*Real.sqrt (F.upper g g) ≤ Cr := by
      rcases hg with rfl | rfl <;> dsimp [Cr] <;>
        nlinarith [mul_nonneg (add_nonneg hBr hBc) (Real.sqrt_nonneg (F.upper p.x p.x)),
          mul_nonneg (add_nonneg hBr hBc) (Real.sqrt_nonneg (F.upper p.y p.y))]
    exact hr.trans (mul_le_mul_of_nonneg_right hcoeff ENNReal.toReal_nonneg)
  exact positive_certificate_of_pair (P.stage D) K _ p L hL J A.profiles (wordWeight β)
    (fun w => wordWeight_abs_le_one β hβ w) (fun _ => i₀) (wordWeight_unit β i₀ hβ₀ J)
    A.attains A.nonnegUnit A.disjoint A.support Q.actual Q.stationary Cr
    (fun g _ => P.stationaryPair D J (hready J) g) herr hreaction
end RitzPk
