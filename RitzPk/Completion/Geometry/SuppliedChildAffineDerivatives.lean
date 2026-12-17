import RitzPk.Completion.Geometry.HostChartTransport
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.ChildAffine
open RitzMain.Analysis.Sobolev Set

variable {d : ℕ}

theorem affine_apply (A : E d ≃ᵃ[ℝ] E d) (x : E d) :
    A x=A.linear x+A 0 := by
  simpa only [vadd_eq_add,add_zero] using! A.toAffineMap.map_vadd (0:E d) x

/-- Covariance of the actual iterated derivative, without a smoothness
premise. Invertibility is essential to this unconditional statement. -/
theorem iteratedFDeriv_comp_affine (f : E d→E d)
    (A : E d≃ᵃ[ℝ]E d) (j : ℕ) (x : E d) :
    iteratedFDeriv ℝ j (f ∘ A) x=
      (iteratedFDeriv ℝ j f (A x)).compContinuousLinearMap
        (fun _=>A.linear.toContinuousLinearMap) := by
  let L : E d≃L[ℝ]E d := A.linear.toContinuousLinearEquiv
  let g : E d→E d := fun y=>f (y+A 0)
  have hcomp : f ∘ A=g ∘ L := by
    funext y
    exact congrArg f (affine_apply A y)
  rw [hcomp]
  have hlin := L.iteratedFDerivWithin_comp_right g
    (uniqueDiffOn_univ : UniqueDiffOn ℝ (Set.univ:Set (E d)))
    (show L x∈(Set.univ:Set (E d)) from mem_univ _) j
  simp only [preimage_univ,iteratedFDerivWithin_univ] at hlin
  rw [hlin]
  have htrans := iteratedFDeriv_comp_add_right (𝕜:=ℝ) (f:=f) j (A 0) (L x)
  rw [show A x = L x + A 0 from affine_apply A x]
  simpa only [g] using!
    congrArg (fun z=>z.compContinuousLinearMap
      (fun _ : Fin j=>A.linear.toContinuousLinearMap)) htrans

theorem iteratedFDeriv_comp_affine_norm (f : E d→E d)
    (A : E d≃ᵃ[ℝ]E d) (j : ℕ) (x : E d) :
    ‖iteratedFDeriv ℝ j (f ∘ A) x‖≤
      ‖iteratedFDeriv ℝ j f (A x)‖*‖A.linear.toContinuousLinearMap‖^j := by
  rw [iteratedFDeriv_comp_affine]
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    (iteratedFDeriv ℝ j f (A x)).norm_compContinuousLinearMap_le
      (fun _ : Fin j=>A.linear.toContinuousLinearMap)

/-- Global affine Lipschitz bounds are genuine operator-norm bounds on
the same affine map's linear part. -/
theorem linear_norm_of_dist (A : E d≃ᵃ[ℝ]E d) {C : ℝ} (hC : 0≤C)
    (hA : ∀ x y,dist (A x) (A y)≤C*dist x y) :
    ‖A.linear.toContinuousLinearMap‖≤C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro x
  have hx := hA x 0
  have he : A.linear x=A x-A 0 := by
    simpa only [vsub_eq_sub,sub_zero] using! A.toAffineMap.linearMap_vsub x 0
  simpa only [dist_eq_norm,sub_zero,← he] using! hx

/-- A literal closed-cell restriction inherits the original extension.
The ambient forward function is unchanged, including outside the cell. -/
def regular_restrict (T : MappedCell d) (K : Set (E d))
    (hK : IsCompact K) (hsub : K⊆T.refCell) {m : ℕ}
    (P : RegularCellExtension T m) :
    RegularCellExtension (Host.restrictCell T K hK hsub) m where
  neighborhood := P.neighborhood
  neighborhood_open := P.neighborhood_open
  contains := hsub.trans P.contains
  regular := P.regular
  nonsingular := fun x hx=>P.nonsingular x (hsub hx)

/-- The same C2 extension is composed with the actual affine map.
Only C1 differentiability, already supplied by C2, is used to transport
the nonsingular first derivative. -/
def regular_reparametrize (T : MappedCell d) (A : E d≃ᵃ[ℝ]E d)
    (P : RegularCellExtension T 2) :
    RegularCellExtension (Host.reparametrizeCell T A) 2 where
  neighborhood := A ⁻¹' P.neighborhood
  neighborhood_open := P.neighborhood_open.preimage A.toAffineMap.continuous_of_finiteDimensional
  contains := fun x hx=>P.contains ((Host.reparametrizeCell_parent T A).1.mapsTo hx)
  regular := by
    have hA : ContDiff ℝ 2 (A:E d→E d) := by
      have he : (A:E d→E d)=fun y=>A.linear.toContinuousLinearMap y+A 0 :=
        funext (affine_apply A)
      rw [he]
      exact A.linear.toContinuousLinearMap.contDiff.add contDiff_const
    exact P.regular.comp hA.contDiffOn (fun _ hx=>hx)
  nonsingular := by
    intro x hx
    have hxA := (Host.reparametrizeCell_parent T A).1.mapsTo hx
    obtain ⟨B,hB⟩ := P.nonsingular (A x) hxA
    let L : E d≃L[ℝ]E d := A.linear.toContinuousLinearEquiv
    refine ⟨L.trans B,?_⟩
    have hf : DifferentiableAt ℝ T.forward (A x) :=
      ((P.regular.contDiffAt (P.neighborhood_open.mem_nhds (P.contains hxA))).differentiableAt
        (by norm_num))
    have hA : HasFDerivAt A A.linear.toContinuousLinearMap x := by
      have he : (A:E d→E d)=fun y=>A.linear.toContinuousLinearMap y+A 0 :=
        funext (affine_apply A)
      rw [he]
      exact A.linear.toContinuousLinearMap.hasFDerivAt.add_const (A 0)
    change fderiv ℝ (T.forward ∘ A) x=(L.trans B).toContinuousLinearMap
    rw [(hf.hasFDerivAt.comp x hA).fderiv,hB]
    rfl

end RitzPk.Completion.Geometry.ChildAffine
