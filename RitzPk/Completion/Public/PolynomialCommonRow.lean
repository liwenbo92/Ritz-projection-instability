import RitzPk.Completion.Inputs.Catalogue
import RitzPk.Certificates.StageFinish
import RitzPk.Completion.Public.PolynomialImages
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter RitzPk.Completion.Inputs
open scoped Classical ENNReal Distributions Topology

variable {d k q : ℕ} {Ω B : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
  {ell Λ ν ε : ℝ} {C : StructuralConstants d B}
  {F : StrongFamily B k hd .nonnegative C ell Λ ν}

/-- Equality of zero extensions for compactly supported data. The map
fixes the core pointwise. Pulling back an AE representative also needs
control of null sets, supplied by the global residual bound. -/
theorem transported_common (hB : Ω ≤ B) (U : CommonInput Ω ε)
    (hU : tsupport U.value ⊆ C.support)
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    {G : PolynomialGeometryConstants} (rates : SharpPolynomialRates X G) (J : ℕ) :
    H01_inclusion (F.inner J) ((X.transport J).map U.u) = H01_inclusion hB U.u := by
  let T := X.transport J
  let b := G.comparison * (F.stage J).maximum^q
  have hL : ∀ x y, dist (T.forward x-x) (T.forward y-y) ≤ |b| *dist x y :=
    fun x y => (rates.lipschitz J x y).trans
      (mul_le_mul_of_nonneg_right (le_abs_self b) dist_nonneg)
  have hrep := pullback_of_residual T (abs_nonneg b) hL _ _ U.representation
  have hfix : U.value ∘ T.inverse = U.value := by
    funext x
    change U.value (T.inverse x) = U.value x
    by_cases hx : x ∈ C.support
    · have he := T.inverse_forward x
      rw [show T.forward x = x from X.supportFixed J x hx] at he
      rw [he]
    · have hx' : T.inverse x ∉ C.support := by
        intro hi
        have he : T.forward (T.inverse x) = T.inverse x :=
          X.supportFixed J _ hi
        rw [T.forward_inverse] at he
        apply hx
        rw [he]
        exact hi
      rw [show U.value (T.inverse x) = 0 from
          image_eq_zero_of_notMem_tsupport (fun h => hx' (hU h)),
        show U.value x = 0 from image_eq_zero_of_notMem_tsupport (fun h => hx (hU h))]
  rw [hfix] at hrep
  apply H01_value_injective B
  rw [H01_inclusion_value,H01_inclusion_value]
  apply Lp.ext
  exact ((T.representation U.u).trans hrep).trans U.representation.symm

end RitzPk.Completion.Public.PolynomialHistory
