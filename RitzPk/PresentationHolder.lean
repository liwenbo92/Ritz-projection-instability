import RitzPk.PresentationDomain

/-!
# Hölder estimates under a rectangular affine change of labels

The linear part need not be injective on ambient space. Both open
neighborhoods enter the chain rule, even at the edges of the closed face.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open Completion
variable {q : ℕ} {α : ℝ}

theorem iterated_affine {f : E N → E d} {U : Set (E N)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ q f U) (A : E d →ᵃ[ℝ] E N) (x : E d) (hx : A x ∈ U) :
    iteratedFDeriv ℝ q (f ∘ A) x = (iteratedFDeriv ℝ q f (A x)).compContinuousLinearMap
      (fun _ => A.linear.toContinuousLinearMap) := by
  let L := A.linear.toContinuousLinearMap
  let T (z : E N) := z + A 0
  let V := T ⁻¹' U
  have ht : ContDiff ℝ q T := contDiff_id.add contDiff_const
  have hV : IsOpen V := hU.preimage ht.continuous
  have hVL : IsOpen (L ⁻¹' V) := hV.preimage L.continuous
  have he : A x = L x + A 0 := aff_apply A x
  have hm : L x ∈ V := by change L x + A 0 ∈ U; rwa [← he]
  have hcomp : f ∘ A = (f ∘ T) ∘ L := funext fun y => congrArg f (aff_apply A y)
  have hc : ContDiffOn ℝ q (f ∘ T) V := hf.comp ht.contDiffOn (fun _ h => h)
  have hh := L.iteratedFDerivWithin_comp_right hc hV.uniqueDiffOn hVL.uniqueDiffOn hm
    (i := q) le_rfl
  rw [iteratedFDerivWithin_of_isOpen q hVL (show x ∈ L ⁻¹' V from hm),
    iteratedFDerivWithin_of_isOpen q hV hm] at hh
  rw [hcomp,hh,he]
  have htrans := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := f) q (A 0) (L x)
  exact congrArg (fun z => z.compContinuousLinearMap (fun _ : Fin q => L)) htrans

theorem aff_dist (A : E d →ᵃ[ℝ] E N) (x y : E d) :
    dist (A x) (A y) ≤ ‖A.linear.toContinuousLinearMap‖ * dist x y := by
  rw [aff_apply A x,aff_apply A y,dist_add_right,dist_eq_norm,dist_eq_norm,← map_sub]
  exact A.linear.toContinuousLinearMap.le_opNorm _

theorem holder_affine {f : E N → E d} {U K : Set (E N)} {S : Set (E d)} (hU : IsOpen U)
    (hK : K ⊆ U) (hf : ContDiffOn ℝ q f U) (A : E d →ᵃ[ℝ] E N)
    (hA : MapsTo A S K) (ha : 0 < α) (hh : TopDerivativeHolder q α f K) :
    TopDerivativeHolder q α (f ∘ A) S := by
  obtain ⟨C,hC,h⟩ := hh
  let L := A.linear.toContinuousLinearMap
  refine ⟨C * ‖L‖ ^ α * ‖L‖ ^ q,by positivity,?_⟩
  intro x hx y hy
  let D z := iteratedFDeriv ℝ q f (A z)
  have he :
      iteratedFDeriv ℝ q (f ∘ A) x - iteratedFDeriv ℝ q (f ∘ A) y =
        (D x - D y).compContinuousLinearMap (fun _ : Fin q => L) := by
    rw [iterated_affine hU hf A x (hK (hA hx)),iterated_affine hU hf A y (hK (hA hy))]
    ext v
    rfl
  rw [he]
  have hb : ‖D x - D y‖ ≤ C * dist (A x) (A y) ^ α := h _ (hA hx) _ (hA hy)
  calc
    _ ≤ ‖D x - D y‖ * ‖L‖ ^ q := by
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        (D x - D y).norm_compContinuousLinearMap_le (fun _ : Fin q => L)
    _ ≤ C * (‖L‖ * dist x y) ^ α * ‖L‖ ^ q := by
      refine mul_le_mul_of_nonneg_right (hb.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (aff_dist A x y) ha.le) hC
    _ = _ := by rw [Real.mul_rpow (norm_nonneg _) dist_nonneg]; ring

end RitzPk.Presentation
