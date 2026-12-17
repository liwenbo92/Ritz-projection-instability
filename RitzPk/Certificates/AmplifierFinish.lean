import RitzPk.Certificates.TreePhysicalBridge
import RitzPk.Certificates.PhysicalProfiles
import RitzPk.Response.RealEigenpair
import RitzPk.Response.WordEnumeration

/-! The real expanding pair, actual copied sources, true capped physical
fields, and positive unit certificate are connected here. The remaining
producer data are the physical tree/mesh and copied-pairing identities
and the smooth detector. The only scheduling losses are fixed factors;
no sparse reindexing of source generation. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped BigOperators ENNReal Distributions
variable {d : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- No complex physical input. A fixed real pair detects the expanding
complex eigenfield. At least one of the two real tests is large. -/
theorem ExpandingPair.realTest_large {M : Module.End ℝ X} (p : ExpandingPair M)
    (L : X →ₗ[ℝ] ℝ) (hL : 0 < (L p.x)^2+(L p.y)^2) (J : ℕ) :
    ∃ g : X, (g = p.x ∨ g = p.y) ∧
      Real.sqrt ((L p.x)^2+(L p.y)^2)*p.gain^J/2 ≤ |L ((M^J) g)| := by
  let a := Real.sqrt ((L p.x)^2+(L p.y)^2)*p.gain^J
  have ha : 0 < a := mul_pos (Real.sqrt_pos.2 hL) (pow_pos (lt_trans zero_lt_one p.gain_gt_one) _)
  have hs := p.test_pair_growth L hL J
  change a ≤ _ at hs
  have hsq : a^2 ≤ (L ((M^J) p.x))^2+(L ((M^J) p.y))^2 := by
    have hr : 0 ≤ (L ((M^J) p.x))^2+(L ((M^J) p.y))^2 := by positivity
    rw [← Real.sq_sqrt hr]
    exact pow_le_pow_left₀ ha.le hs 2
  by_cases hx : a/2 ≤ |L ((M^J) p.x)|
  · exact ⟨p.x,Or.inl rfl,hx⟩
  · refine ⟨p.y,Or.inr rfl,?_⟩
    by_contra hy
    have hxs := pow_lt_pow_left₀ (lt_of_not_ge hx) (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
    have hys := pow_lt_pow_left₀ (lt_of_not_ge hy) (abs_nonneg _) (by decide : (2:ℕ) ≠ 0)
    rw [sq_abs] at hxs hys
    nlinarith [sq_pos_of_pos ha]

/-- One generation. The exact signed-source pairing with the stationary
physical field is a producer identity. This theorem then uses the capped
physical field and the actual trial-space dual to obtain a positive
certificate, keeping its pointwise gradient budget. -/
theorem positive_certificate_of_pair {ι : Type*} [Fintype ι]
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
    ∃ P : PositiveStageCertificate T K (Real.sqrt ((L p.x)^2+(L p.y)^2)*p.gain^J/12) C,
      ∀ x, ‖gradient (P.input : E d → ℝ) x‖ ≤ ‖gradient (profileTestLinear T.D ψ c : E d → ℝ) x‖ := by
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
  refine ⟨⟨w,hsup.trans (iUnion_subset hsupport),hn,hun,z g,?_,hreact g hg⟩,hgrad⟩
  linarith
end RitzPk
