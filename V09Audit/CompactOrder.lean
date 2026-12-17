import V09Audit.BandCone

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar.Material
open Set

/-- Quadratic forms with a pointwise upper bound form a compact family of
diagonals in the topology of pointwise convergence. The bound need not be
a quadratic form, and no finite-dimensional hypothesis is needed. -/
theorem order_compact {X : Type*} [AddCommGroup X] [Module ℝ X] (b : X → ℝ) :
    IsCompact (diagonal '' {S : RealAction X | actionSymmetric S ∧ actionPSD S ∧
      ∀ x, S x x ≤ b x}) := by
  let K := diagonal '' {S : RealAction X | actionSymmetric S ∧ actionPSD S ∧
      ∀ x, S x x ≤ b x}
  let T := {f : X → ℝ | ∀ x, f x ∈ Icc 0 (b x)}
  have ht : IsCompact T := isCompact_pi_infinite (X := fun _ : X => ℝ)
    (s := fun x => Icc 0 (b x)) (fun _ => isCompact_Icc)
  have sub : K ⊆ T := by
    rintro _ ⟨S,⟨_,hn,hu⟩,rfl⟩ x
    exact ⟨hn x,hu x⟩
  apply ht.of_isClosed_subset _ sub
  apply isClosed_of_closure_subset
  intro f hf
  have hbox : f ∈ T := closure_minimal sub ht.isClosed hf
  let F := fun (g : X → ℝ) (x y : X) => (g (x+y) - g x - g y)/2
  have hF (x y : X) : Continuous (fun g => F g x y) :=
    (((continuous_apply (x+y)).sub (continuous_apply x)).sub (continuous_apply y)).div_const 2
  have pol (S : RealAction X) (hs : actionSymmetric S) (x y : X) :
      F (diagonal S) x y = S x y := by
    simp only [F,diagonal,map_add,LinearMap.add_apply,hs y x]
    ring
  have keep {p q : (X → ℝ) → ℝ} (hp : Continuous p) (hq : Continuous q)
      (h : ∀ S : RealAction X, actionSymmetric S → p (diagonal S) = q (diagonal S)) :
      p f = q f := by
    apply closure_minimal (s := K) _ (isClosed_eq hp hq) hf
    rintro _ ⟨S,⟨hs,_,_⟩,rfl⟩
    exact h S hs
  have symm (x y : X) : F f x y = F f y x := by
    unfold F
    rw [add_comm x y]
    ring
  have add (x y z : X) : F f (x+y) z = F f x z + F f y z := by
    apply keep (hF _ _) ((hF _ _).add (hF _ _))
    intro S hs
    simp only [pol S hs,map_add,LinearMap.add_apply,Pi.add_apply]
  have smul (c : ℝ) (x y : X) : F f (c • x) y = c * F f x y := by
    apply keep (hF _ _) ((hF _ _).const_mul c)
    intro S hs
    simp only [pol S hs,map_smul,LinearMap.smul_apply,smul_eq_mul]
  have diag (x : X) : F f x x = f x := by
    apply keep (hF x x) (continuous_apply x)
    exact fun S hs => pol S hs x x
  let S : RealAction X := LinearMap.mk₂ ℝ (F f) add smul
    (by intro x y z; rw [symm x (y+z),add,symm y x,symm z x])
    (by intro c x y; rw [symm x (c • y),smul,symm y x]; rfl)
  exact ⟨S,⟨symm,fun x => ((hbox x).1.trans_eq (diag x).symm),
    fun x => (diag x).trans_le (hbox x).2⟩,funext diag⟩

end RitzPk.Completion.Planar.Material
