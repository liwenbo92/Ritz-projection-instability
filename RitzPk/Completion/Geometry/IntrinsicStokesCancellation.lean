import RitzPk.Completion.Geometry.IntrinsicStokesDifferences

/-!
# Alternating cancellation after moving the first difference

The finite product difference uses the unshifted factors before the
chosen index and the shifted factors after it. At each index the
permutations cancel in pairs. No analytic limit is taken here.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Intrinsic.Stokes
open RitzMain.Analysis.Sobolev
open scoped BigOperators
variable {d : ℕ}

def others (s : Finset (Fin d)) (f g : Fin d → ℝ) (i : Fin d) : ℝ :=
  ∏ j ∈ s.erase i, if j < i then f j else g j

theorem telescope (s : Finset (Fin d)) (f g : Fin d → ℝ) :
    (∏ i ∈ s, f i) - (∏ i ∈ s, g i) =
      ∑ i ∈ s, (f i - g i) * others s f g i := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hs ih =>
    have ha : a ∉ s := fun h => (lt_irrefl a) (hs a h)
    have hlast : others (insert a s) f g a = ∏ j ∈ s, f j := by
      unfold others
      rw [Finset.erase_insert ha]
      exact Finset.prod_congr rfl (fun j hj => if_pos (hs j hj))
    have hprior (i : Fin d) (hi : i ∈ s) :
        others (insert a s) f g i = g a * others s f g i := by
      have hia := hs i hi
      have ha' : a ∉ s.erase i := fun h => ha (Finset.mem_erase.mp h).2
      unfold others
      rw [Finset.erase_insert_of_ne hia.ne', Finset.prod_insert ha',
        if_neg (not_lt.mpr hia.le)]
    rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.sum_insert ha,hlast]
    calc
      _ = (f a - g a) * (∏ j ∈ s, f j) +
          g a * ((∏ j ∈ s, f j) - (∏ j ∈ s, g j)) := by ring
      _ = _ := by
        rw [ih, Finset.mul_sum]
        apply congrArg (fun z => (f a - g a) * (∏ j ∈ s, f j) + z)
        apply Finset.sum_congr rfl
        intro i hi
        rw [hprior i hi]
        ring

def weight (o : Fin d) (G : Fin d → E d → ℝ) (h : ℝ) (x : E d)
    (σ : Equiv.Perm (Fin d)) : ℝ :=
  G o x * (((Equiv.Perm.sign σ : ℤ) : ℝ) / h)

theorem weight_swap {o i : Fin d} (hoi : o < i)
    (G : Fin d → E d → ℝ) (h : ℝ) (x : E d) (σ : Equiv.Perm (Fin d)) :
    weight o G h x (σ * Equiv.swap o i) = -weight o G h x σ := by
  unfold weight
  rw [map_mul,Equiv.Perm.sign_swap hoi.ne]
  simp
  ring

theorem others_swap {o i : Fin d} (hoi : o < i)
    (G : Fin d → E d → ℝ) (h : ℝ) (x : E d) (σ : Equiv.Perm (Fin d)) :
    others (tail o) (base o G h x (σ * Equiv.swap o i))
      (stokesStep G h x (σ * Equiv.swap o i)) i =
    others (tail o) (base o G h x σ) (stokesStep G h x σ) i := by
  unfold others
  apply Finset.prod_congr rfl
  intro j hj
  obtain ⟨hji,hj'⟩ := Finset.mem_erase.mp hj
  have hjo : j ≠ o := (Finset.mem_erase.mp hj').1
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · rw [if_pos hlt,if_pos hlt,base_swap G h x σ hjo hlt]
  · rw [if_neg (not_lt.mpr hgt.le),if_neg (not_lt.mpr hgt.le),step_swap G h x σ hoi hgt]

theorem cancel_at_index {o i : Fin d} (hoi : o < i)
    (G : Fin d → E d → ℝ) (h : ℝ) (x : E d) :
    (∑ σ : Equiv.Perm (Fin d), weight o G h x σ *
      ((base o G h x σ i - stokesStep G h x σ i) *
        others (tail o) (base o G h x σ) (stokesStep G h x σ) i)) = 0 := by
  apply Finset.sum_involution (fun σ _ => σ * Equiv.swap o i)
  · intro σ _
    rw [weight_swap hoi, mixed_swap G h x σ hoi, others_swap hoi,neg_mul,add_neg_cancel]
  · intro σ _ _ he
    have he' := congrArg (fun τ : Equiv.Perm (Fin d) => τ o) he
    change (σ * Equiv.swap o i) o = σ o at he'
    rw [perm_swap_apply, Equiv.swap_apply_left] at he'
    exact hoi.ne' (σ.injective he')
  · exact fun _ _ => Finset.mem_univ _
  · intro σ _
    apply Equiv.ext
    intro j
    rw [perm_swap_apply,perm_swap_apply,Equiv.swap_apply_self]

/-- Both products are evaluated at the same point after translating the
positive term in the first coordinate difference. -/
theorem cancel {o : Fin d} (ho : ∀ j, o ≤ j) (G : Fin d → E d → ℝ)
    (h : ℝ) (x : E d) :
    (∑ σ : Equiv.Perm (Fin d), weight o G h x σ *
      ((∏ j ∈ tail o, base o G h x σ j) - (∏ j ∈ tail o, stokesStep G h x σ j))) = 0 := by
  simp only [telescope,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  exact cancel_at_index (lt_of_le_of_ne (ho i) (Finset.mem_erase.mp hi).1.symm) G h x

end RitzPk.Completion.Geometry.Intrinsic.Stokes
