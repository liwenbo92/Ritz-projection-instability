import RitzMain.Analysis.BarycentricStiffness
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic

/-!
# Differences along an ordered coordinate path

The unshifted tail omits the first edge of the path. Comparing it with
the full tail changes one factor at a time. The mixed difference at that
factor is symmetric under exchange of the two corresponding directions.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Intrinsic
open RitzMain.Analysis.Sobolev
open scoped BigOperators
variable {d : ℕ}

def stokesPrefix (σ : Equiv.Perm (Fin d)) (j : Fin d) : E d :=
  ∑ i ∈ Finset.univ.filter (fun i => i < j), EuclideanSpace.single (σ i) (1 : ℝ)

def stokesStep (G : Fin d → E d → ℝ) (h : ℝ) (x : E d)
    (σ : Equiv.Perm (Fin d)) (j : Fin d) : ℝ :=
  (G j (x + h • (stokesPrefix σ j + EuclideanSpace.single (σ j) (1 : ℝ))) -
    G j (x + h • stokesPrefix σ j)) / h

namespace Stokes

def edge (σ : Equiv.Perm (Fin d)) (i : Fin d) : E d :=
  EuclideanSpace.single (σ i) (1 : ℝ)

def tail (o : Fin d) := Finset.univ.erase o

def offset (o : Fin d) (σ : Equiv.Perm (Fin d)) (j : Fin d) : E d :=
  ∑ i ∈ (tail o).filter (fun i => i < j), edge σ i

def diff (f : E d → ℝ) (h : ℝ) (x u : E d) : ℝ := (f (x+h • u) - f x) / h

def base (o : Fin d) (G : Fin d → E d → ℝ) (h : ℝ) (x : E d)
    (σ : Equiv.Perm (Fin d)) (j : Fin d) : ℝ :=
  diff (G j) h (x + h • offset o σ j) (edge σ j)

theorem mixed_difference (f : E d → ℝ) (h : ℝ) (x u v : E d) :
    diff f h x u - diff f h (x+h • v) u =
      diff f h x v - diff f h (x+h • u) v := by
  unfold diff
  rw [add_right_comm x (h • v) (h • u)]
  ring

theorem prefix_first (σ : Equiv.Perm (Fin d)) {o : Fin d}
    (ho : ∀ j, o ≤ j) : stokesPrefix σ o = 0 := by
  have he : Finset.univ.filter (fun i => i < o) = ∅ := by
    ext i
    simp [not_lt.mpr (ho i)]
  simp only [stokesPrefix, he, Finset.sum_empty]

theorem prefix_split (σ : Equiv.Perm (Fin d)) {o j : Fin d} (hoj : o < j) :
    stokesPrefix σ j = offset o σ j + edge σ o := by
  let S := Finset.univ.filter (fun i => i < j)
  have ho : o ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hoj⟩
  have he : S.erase o = (tail o).filter (fun i => i < j) := by
    ext i
    simp [S,tail]
  change (∑ i ∈ S, edge σ i) = _
  simpa only [offset, he] using (Finset.sum_erase_add S (edge σ) ho).symm

theorem full_step (G : Fin d → E d → ℝ) (h : ℝ) (x : E d)
    (σ : Equiv.Perm (Fin d)) {o j : Fin d} (hoj : o < j) :
    stokesStep G h x σ j =
      diff (G j) h ((x + h • offset o σ j) + h • edge σ o) (edge σ j) := by
  simp only [stokesStep, prefix_split σ hoj, diff, edge, smul_add, add_assoc]

theorem base_shift (G : Fin d → E d → ℝ) (h : ℝ) (x : E d)
    (σ : Equiv.Perm (Fin d)) {o j : Fin d} (hoj : o < j) :
    base o G h (x+h • edge σ o) σ j = stokesStep G h x σ j := by
  rw [full_step G h x σ hoj]
  unfold base
  rw [add_right_comm x (h • edge σ o) (h • offset o σ j)]

theorem perm_swap_apply (σ : Equiv.Perm (Fin d)) (o i k : Fin d) :
    (σ * Equiv.swap o i) k = σ (Equiv.swap o i k) := rfl

theorem edge_swap (σ : Equiv.Perm (Fin d)) {o i j : Fin d}
    (hjo : j ≠ o) (hji : j ≠ i) :
    edge (σ * Equiv.swap o i) j = edge σ j := by
  simp only [edge,perm_swap_apply,Equiv.swap_apply_of_ne_of_ne hjo hji]

theorem offset_swap (σ : Equiv.Perm (Fin d)) (o : Fin d) {i j : Fin d}
    (hji : j ≤ i) : offset o (σ * Equiv.swap o i) j = offset o σ j := by
  apply Finset.sum_congr rfl
  intro k hk
  obtain ⟨hk',hkj⟩ := Finset.mem_filter.mp hk
  exact edge_swap σ (Finset.mem_erase.mp hk').1 (hkj.trans_le hji).ne

theorem prefix_swap (σ : Equiv.Perm (Fin d)) {o i j : Fin d}
    (hoi : o < i) (hij : i < j) :
    stokesPrefix (σ * Equiv.swap o i) j = stokesPrefix σ j := by
  let S := Finset.univ.filter (fun k => k < j)
  have hmap (k : Fin d) (hk : k ∈ S) : Equiv.swap o i k ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    by_cases hko : k = o
    · rw [hko, Equiv.swap_apply_left]
      exact hij
    by_cases hki : k = i
    · rw [hki, Equiv.swap_apply_right]
      exact hoi.trans hij
    rw [Equiv.swap_apply_of_ne_of_ne hko hki]
    exact (Finset.mem_filter.mp hk).2
  unfold stokesPrefix
  refine Finset.sum_bij (fun k _ => Equiv.swap o i k) hmap ?_ ?_ (fun _ _ => rfl)
  · intro k _ l _ h
    exact (Equiv.swap o i).injective h
  · intro k hk
    exact ⟨_,hmap k hk,Equiv.swap_apply_self o i k⟩

/-- Before the varied factor, neither exchanged direction occurs. -/
theorem base_swap (G : Fin d → E d → ℝ) (h : ℝ) (x : E d)
    (σ : Equiv.Perm (Fin d)) {o i j : Fin d} (hjo : j ≠ o) (hji : j < i) :
    base o G h x (σ * Equiv.swap o i) j = base o G h x σ j := by
  unfold base
  rw [offset_swap σ o hji.le, edge_swap σ hjo hji.ne]

/-- After the varied factor, both exchanged directions occur in the prefix. -/
theorem step_swap (G : Fin d → E d → ℝ) (h : ℝ) (x : E d)
    (σ : Equiv.Perm (Fin d)) {o i j : Fin d} (hoi : o < i) (hij : i < j) :
    stokesStep G h x (σ * Equiv.swap o i) j = stokesStep G h x σ j := by
  have he : (σ * Equiv.swap o i) j = σ j := by
    rw [perm_swap_apply,Equiv.swap_apply_of_ne_of_ne (hoi.trans hij).ne' hij.ne']
  unfold stokesStep
  rw [prefix_swap σ hoi hij,he]

theorem mixed_swap (G : Fin d → E d → ℝ) (h : ℝ) (x : E d)
    (σ : Equiv.Perm (Fin d)) {o i : Fin d} (hoi : o < i) :
    base o G h x (σ * Equiv.swap o i) i - stokesStep G h x (σ * Equiv.swap o i) i =
      base o G h x σ i - stokesStep G h x σ i := by
  rw [full_step G h x _ hoi, full_step G h x σ hoi]
  unfold base
  have hl : edge (σ * Equiv.swap o i) i = edge σ o := by
    simp only [edge, perm_swap_apply, Equiv.swap_apply_right]
  have hr : edge (σ * Equiv.swap o i) o = edge σ i := by
    simp only [edge, perm_swap_apply, Equiv.swap_apply_left]
  rw [offset_swap σ o (le_refl i),hl,hr]
  exact mixed_difference _ _ _ _ _

end Stokes
end RitzPk.Completion.Geometry.Intrinsic
