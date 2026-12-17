import RitzPk.Completion.Geometry.TransitionRank
import RitzPk.Completion.Geometry.TransitionShape

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Step
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set
open scoped Classical
variable {d N : ℕ}

abbrev Point (d : ℕ) := Fin d → ℝ
def P (d : ℕ) := orderedUnitSimplex (Equiv.refl (Fin d))

/-- The reference library orders cumulative coordinates from largest to smallest. -/
def p (i : Fin d) : ℝ := (d - (i.val : ℝ)) / ((d:ℝ)+1)
theorem reverse_p (i : Fin d) :
    p i.rev = ((i.val : ℝ)+1) / ((d:ℝ)+1) := by
  have h : i.rev.val + i.val + 1 = d := by simp only [Fin.val_rev]; omega
  have h' : (i.rev.val:ℝ) + i.val + 1 = d := by exact_mod_cast h
  unfold p
  congr 1
  linarith

def z (N : ℕ) (i : Fin d) := ⌊((N:ℝ)-1)*p i⌋₊
def o (N : ℕ) (i : Fin d) := p i + (p i - ((z N i : ℝ)+p i)/N)
def half (N : ℕ) (x : Point d) : Point d := fun i => (o N i + x i)/2
def site (a r : ℕ) (x : Point d) : Point d :=
  fun i => p i + dyadic a * ((r:ℝ) + x i - p i)
def target (d a r : ℕ) := site a r '' P d

theorem p_bounds (i : Fin d) : 1/((d:ℝ)+1) ≤ p i ∧ p i ≤ 1-1/((d:ℝ)+1) := by
  have hi : (i.val:ℝ)+1 ≤ d := by exact_mod_cast i.isLt
  unfold p
  constructor <;> field_simp <;> linarith [Nat.cast_nonneg (α := ℝ) i.val]

theorem p_gap {i j : Fin d} (h : i < j) : p j + 1/((d:ℝ)+1) ≤ p i := by
  have hij : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
  unfold p
  field_simp
  linarith

theorem rounding (h : 0 < N) (i : Fin d) :
    (z N i : ℝ) ≤ ((N:ℝ)-1)*p i ∧ ((N:ℝ)-1)*p i < (z N i:ℝ)+1 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h
  exact ⟨Nat.floor_le (mul_nonneg (sub_nonneg.mpr hn)
    (le_trans (by positivity) (p_bounds i).1)),Nat.lt_floor_add_one _⟩

theorem offset (h : 0 < N) (i : Fin d) : p i ≤ o N i ∧ o N i < p i + 1/N := by
  have hn : (0:ℝ) < N := by exact_mod_cast h
  obtain ⟨hl,hu⟩ := rounding h i
  unfold o
  constructor
  · exact le_add_of_nonneg_right (sub_nonneg.mpr ((div_le_iff₀ hn).mpr (by linarith)))
  · rw [add_lt_add_iff_left,sub_lt_iff_lt_add,← add_div]
    exact (lt_div_iff₀ hn).mpr (by linarith)

def Large (d N : ℕ) := 4*(d+1)+1 ≤ N
theorem Large.pos (h : Large d N) : 0 < N := by unfold Large at h; omega

theorem Large.ratio (h : Large d N) : 4 ≤ ((N:ℝ)-1)*(1/((d:ℝ)+1)) := by
  have h' : 4*((d:ℝ)+1)+1 ≤ N := by exact_mod_cast h
  field_simp
  linarith

theorem Large.room (h : Large d N) (i : Fin d) : z N i + 3 ≤ N := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h.pos
  have hu := mul_le_mul_of_nonneg_left (p_bounds i).2 (sub_nonneg.mpr hn)
  have he : (z N i:ℝ)+3 ≤ N := by nlinarith only [h.ratio,hu,(rounding h.pos i).1]
  exact_mod_cast he

theorem Large.strict (h : Large d N) : StrictAnti (z N : Fin d → ℕ) := by
  intro i j hij
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h.pos
  have hu := mul_le_mul_of_nonneg_left (p_gap hij) (sub_nonneg.mpr hn)
  have he : (z N j:ℝ) < z N i := by
    nlinarith only [h.ratio,hu,(rounding h.pos i).2,(rounding h.pos j).1]
  exact_mod_cast he

def address (h : Large d N) (r : ℕ) (hr : r ≤ 2) (i : Fin d) : Fin N :=
  ⟨z N i + r,by have := h.room i; omega⟩

theorem valid (h : Large d N) (r : ℕ) (hr : r ≤ 2) :
    orderedCellAdmissible N h.pos (address h r hr) (Equiv.refl _) := by
  apply (orderedCellAdmissible_iff_base_rank_order _ _ _ _).mpr
  exact ⟨fun _ _ hij => Fin.mk_le_mk.mpr (Nat.add_le_add_right (h.strict.antitone hij) _),
    fun _ _ hij _ => hij⟩

theorem clearance (h : Large d N) :
    let c := 1 / (2*((d:ℝ)+1))
    (∀ i : Fin d, c ≤ o N i ∧ o N i ≤ 1-c) ∧
    (∀ i j : Fin d, i < j → o N j + c ≤ o N i) := by
  have hn : (0:ℝ) < N := by exact_mod_cast h.pos
  have hs : 1/(N:ℝ) ≤ 1/(2*((d:ℝ)+1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show 2*(d+1) ≤ N by unfold Large at h; omega)
  have he : 1 / ((d:ℝ)+1) = 2 * (1 / (2*((d:ℝ)+1))) := by field_simp
  dsimp only
  constructor
  · intro i
    constructor <;> linarith [(p_bounds i).1,(p_bounds i).2,(offset h.pos i).1,(offset h.pos i).2]
  · intro i j hij
    linarith [(p_gap hij),(offset h.pos i).1,(offset h.pos j).2]

end RitzPk.FitV8.Step
