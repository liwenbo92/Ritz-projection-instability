import RitzPk.Response.RelativeConvergence

noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]

theorem action_domination_exists (L D : RealAction X)
    (hLs : actionSymmetric L) (hLp : actionPositive L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x, D x x ≤ C*L x x := by
  classical
  let b := Module.finBasis ℝ X
  let δ : ℝ := 1+∑ i, ∑ j, |D (b i) (b j)|
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have he (i j : Fin (Module.finrank ℝ X)) : |D (b i) (b j)| ≤ δ := by
    have h₁ := Finset.single_le_sum (fun l (_ : l ∈ Finset.univ) => abs_nonneg (D (b i) (b l)))
      (Finset.mem_univ j)
    have h₂ := Finset.single_le_sum
      (fun l (_ : l ∈ Finset.univ) => Finset.sum_nonneg (fun a (_ : a ∈ Finset.univ) => abs_nonneg (D (b l) (b a))))
      (Finset.mem_univ i)
    dsimp [δ]
    linarith
  let C := δ*coordinateTotal b L hLp+1
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith [mul_pos hδ (coordinateTotal_pos b L hLp)]
  refine ⟨C,hC,?_⟩
  intro x
  have hb := action_basis_bound b L hLp hLs D δ hδ.le he x
  have hx := actionPositive_psd L hLp x
  dsimp [C]
  nlinarith

namespace ResponseFrame
variable {H ι : Type*} [AddCommGroup H] [Module ℝ H]
  [FiniteDimensional ℝ H] [Fintype ι]
variable (F : ResponseFrame H X ι) (S : F.FixedResponse)

/-- Every fixed response admits a strict positive floor, not only the
particular response selected by monotone iteration. -/
theorem fixedFloor_exists : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
    ∀ x, (1-θ)*S.S x x ≤ F.lower x x := by
  obtain ⟨C,hC,hbound⟩ := action_domination_exists F.lower S.S
    (F.response_symm 0 zeroSymm zeroPSD) (F.response_positive 0 zeroPSD)
  let K := C+1
  have hK : 1 < K := by dsimp [K]; linarith
  let θ := 1-1/K
  refine ⟨θ,?_,?_,?_⟩
  · have h : 1/K < 1 := (div_lt_iff₀ (by linarith : 0 < K)).mpr
      (by simpa only [one_mul] using hK)
    dsimp [θ]
    linarith
  · dsimp [θ]
    linarith [one_div_pos.mpr (by linarith : 0 < K)]
  · intro x
    have hL : 0 ≤ F.lower x x := F.response_psd 0 zeroPSD x
    have hb : S.S x x ≤ K*F.lower x x := by dsimp [K]; nlinarith [hbound x]
    have ht : 1-θ = 1/K := by dsimp [θ]; ring
    rw [ht,one_div,mul_comm,← div_eq_mul_inv]
    exact (div_le_iff₀ (by linarith : 0 < K)).mpr (by linarith)

theorem fixed_capDomination_exists (C : RealAction X) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ x, C x x ≤ c*S.S x x :=
  action_domination_exists S.S C S.symm (F.fixed_positive S)

end ResponseFrame
end RitzPk
