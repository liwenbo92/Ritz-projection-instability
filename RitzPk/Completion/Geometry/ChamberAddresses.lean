import RitzPk.Completion.Geometry.ChamberDigits

/-!
# Absolute addresses in the ordered simplex

All jumps read consecutive bits of one periodic word. Only the insertion
slot gets the additional three-unit translation. As a result both slots
are determined by the new absolute level, even if intermediate levels
were skipped or the exterior scale was changed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Chamber.Digits
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar Set
open RitzMain.Analysis.ScaleSelection
open Transition (Point Addr Cell Order scale box basis cell_subset)
open scoped Classical

variable {d m a : ℕ}

def extra (t : Bool) : ℕ := if t then 3 else 0

def address (d m : ℕ) {a : ℕ} (ha : d+5 ≤ a) (t : Bool) : Addr d a :=
  fun i => ⟨code d m a i + extra t, by
    have h := ((margins d m a ha).1 i).2
    unfold extra
    split <;> omega⟩

theorem deep (d m : ℕ) {a : ℕ} (ha : d+5 ≤ a) (t : Bool) :
    Deep (address d m ha t) 8 := by
  obtain ⟨hedge,hgap⟩ := margins d m a ha
  intro x hx
  constructor
  · intro i
    have hb := hedge i
    have hlo : 8 ≤ (address d m ha t i).val := by
      change 8 ≤ code d m a i + extra t
      omega
    have hhi : (address d m ha t i).val + 1 + 8 ≤ 2^a := by
      change code d m a i + extra t + 1 + 8 ≤ 2^a
      unfold extra
      split <;> omega
    have h1 : (8:ℝ) ≤ address d m ha t i := by exact_mod_cast hlo
    have h2 : (address d m ha t i : ℝ)+1+8 ≤ scale a := by unfold scale; exact_mod_cast hhi
    exact ⟨h1.trans (hx i).1,by linarith only [h2,(hx i).2]⟩
  · intro i j hij
    have hh : (address d m ha t j).val+1+8 ≤ (address d m ha t i).val := by
      have := hgap i j hij
      change code d m a j + extra t + 1 + 8 ≤ code d m a i + extra t
      omega
    have h : (address d m ha t j : ℝ)+1+8 ≤ address d m ha t i := by exact_mod_cast hh
    linarith only [(hx i).1,(hx j).2,h]

theorem disjoint (m : ℕ) (hd : 0 < d) (ha : d+5 ≤ a) :
    Disjoint (box (address d m ha false)) (box (address d m ha true)) := by
  let i : Fin d := ⟨0,hd⟩
  have hn : (address d m ha true i).val = (address d m ha false i).val+3 := by
    simp [address,extra]
  have h : (address d m ha true i : ℝ) = (address d m ha false i : ℝ)+3 := by
    exact_mod_cast hn
  apply disjoint_left.mpr
  intro x hx hy
  linarith only [h,(hx i).2,(hy i).1]

theorem distinct (m : ℕ) (hd : 0 < d) (ha : d+5 ≤ a) :
    basisCellVertices (basis (address d m ha false) (Equiv.refl (Fin d))) ≠
      basisCellVertices (basis (address d m ha true) (Equiv.refl (Fin d))) := by
  let V := fun t => basis (address d m ha t) (Equiv.refl (Fin d))
  have hi (t : Bool) : (basisCellVertices (V t) : Cell d) ⊆ box (address d m ha t) := by
    rw [coe_basisCellVertices]
    exact (subset_convexHull ℝ _).trans (cell_subset _ _)
  intro he
  obtain ⟨x,hx⟩ := basisCellVertices_nonempty (V false)
  have hx' : x ∈ basisCellVertices (V true) := by
    change x ∈ basisCellVertices (basis (address d m ha true) (Equiv.refl (Fin d)))
    rw [← he]
    exact hx
  exact disjoint_left.mp (disjoint m hd ha) (hi false hx) (hi true hx')

/-- A total formula. The host is only used when a positive jump carries
the margin proof. At level zero the active origin is zero. -/
def position (d m : ℕ) (t : Bool) : Point d :=
  fun i => ((code d 0 m i : ℝ) + (extra t : ℝ)) / scale m

theorem position_zero (d : ℕ) : position d 0 false = 0 := by
  funext i
  simp [position,code_zero,extra]

theorem compose (d m : ℕ) {a : ℕ} (ha : d+5 ≤ a) (t : Bool) :
    position d m false + dyadic m • gridOrigin (address d m ha t) =
      position d (m+a) t := by
  funext i
  have h := code_add d 0 m a i
  rw [Nat.zero_add] at h
  have hcast : (code d 0 (m+a) i : ℝ) = scale a * (code d 0 m i : ℝ) +
      (code d m a i : ℝ) := by unfold scale; exact_mod_cast h
  have hs : scale (m+a) = scale m * scale a := by
    unfold scale
    rw [pow_add,Nat.cast_mul]
  have h1 := (Transition.scale_pos m).ne'
  have h2 := (Transition.scale_pos a).ne'
  change ((code d 0 m i : ℝ) + (extra false : ℝ)) / scale m +
    dyadic m * (((code d m a i + extra t : ℕ) : ℝ) / scale a) =
    ((code d 0 (m+a) i : ℝ) + (extra t : ℝ)) / scale (m+a)
  rw [Nat.cast_add,show extra false = 0 by rfl,Nat.cast_zero,hcast,hs,← Transition.inv_scale]
  field_simp
  <;> ring

end RitzPk.Completion.Geometry.Chamber.Digits
