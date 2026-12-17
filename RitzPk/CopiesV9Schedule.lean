import RitzPk.CopiesV9Small
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped BigOperators ENNReal Distributions
variable {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]

theorem all_certificate {ι : Type*} [Fintype ι]
    (T : TrialStage d) (K : Set (E d)) (M : Module.End ℝ X) (p : ExpandingPair M)
    (L : X →ₗ[ℝ] ℝ) (hL : 0 < (L p.x)^2+(L p.y)^2) (J : ℕ)
    (ψ : ι → TestFunction T.D ℝ ⊤) (c : ι → ℝ) (hc : ∀ i, c i = 1)
    (i₀ : ι) (hunit : ∀ i, ∃ x, ψ i x = 1)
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
        P.input = profileTestLinear T.D ψ c := by
  obtain ⟨g,hg,hlarge⟩ := p.realTest_large L hL J
  have hsig := herr g hg
  rw [hpair g hg] at hsig
  have htri : |L ((M^J) g)| ≤ |L ((M^J) g)-H01_dirichlet T.D (H01_test T.D (profileTestLinear T.D ψ c)) (z g)|+
      |H01_dirichlet T.D (H01_test T.D (profileTestLinear T.D ψ c)) (z g)| := by
    calc
      _ = |(L ((M^J) g)-H01_dirichlet T.D (H01_test T.D (profileTestLinear T.D ψ c)) (z g))+
            H01_dirichlet T.D (H01_test T.D (profileTestLinear T.D ψ c)) (z g)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  let f := fun i => (ψ i : E d → ℝ)
  have hfun : (profileTestLinear T.D ψ c : E d → ℝ) = profileSum f c :=
    funext (profileTestLinear_apply T.D ψ c)
  have h := profileSum_unit_bounds f c hdisj hb (fun i => by simp [hc i])
  refine ⟨g,hg,⟨profileTestLinear T.D ψ c,?_,?_,?_,z g,?_,hreact g hg⟩,rfl,rfl⟩
  · rw [hfun]
    exact (profileSum_tsupport_subset f c (isClosed_iUnion_of_finite (fun _ => isClosed_closure))
      (fun i => Set.subset_iUnion (fun j => tsupport (f j)) i)).trans (iUnion_subset hsupport)
  · intro x; rw [hfun]; exact (h x).1
  · apply smooth_unit_essential
    · intro x; rw [hfun,abs_of_nonneg (h x).1]; exact (h x).2
    obtain ⟨x,hx⟩ := profileSum_attains_one f c hdisj i₀ (hc i₀) (hunit _)
    exact ⟨x,by rw [hfun,hx,abs_one]⟩
  linarith only [hsig,htri,hlarge,abs_nonneg (H01_dirichlet T.D (H01_test T.D (profileTestLinear T.D ψ c)) (z g))]
end RitzPk
end

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped ENNReal Distributions BigOperators
variable {d : ℕ} {H X ι : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X] [Fintype ι]

theorem all_schedule (F : ResponseFrame H X ι) (S : F.FixedResponse)
    (C : RealAction X) (hC : actionPSD C) (hs : actionSymmetric C) (cCap θ : ℝ)
    (hcCap : 1 ≤ cCap) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hfloor : ∀ x, (1-θ)*S.S x x ≤ F.lower x x) (hdom : ∀ x, C x x ≤ cCap*S.S x x)
    (β : ι → ℝ) (hβ : ∀ i, β i = 1) (i₀ : ι)
    (p : ExpandingPair (childSum (F.transfer S) (fun i => F.weight i*β i)))
    (L : X →ₗ[ℝ] ℝ) (hL : 0 < (L p.x)^2+(L p.y)^2)
    (K : Set (E d)) (Broot Bcollar B E₀ : ℝ) (hBr : 0 ≤ Broot) (hBc : 0 ≤ Bcollar)
    (hB : 0 ≤ B) (hE : 0 ≤ E₀)
    (P : CanonicalTreeFamily F S C hC β K Broot Bcollar B E₀ L) :
    ∃ (b D₀ : ℕ) (reaction : ℝ) (hready : ∀ J, J < 2*(D₀+b*J)),
      1 ≤ b ∧ 1 ≤ D₀ ∧ 0 < reaction ∧
      ∀ J : ℕ, ∃ g : X, (g = p.x ∨ g = p.y) ∧
        ∃ cert : PositiveStageCertificate (P.stage (2*(D₀+b*J))) K
            (Real.sqrt ((L p.x)^2+(L p.y)^2)*p.gain^J/12) reaction,
          cert.dual = (P.depth (2*(D₀+b*J))).actual g ∧
          cert.input = (P.copied (2*(D₀+b*J)) J (hready J)).signed := by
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
  exact all_certificate (P.stage D) K _ p L hL J A.profiles (wordWeight β)
    (fun w => by simp [wordWeight,hβ]) (fun _ => i₀)
    A.attains A.nonnegUnit A.disjoint A.support Q.actual Q.stationary Cr
    (fun g _ => P.stationaryPair D J (hready J) g) herr hreaction

end RitzPk
