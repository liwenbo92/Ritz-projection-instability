import RitzPk.PlaceV5Net
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {m : ℕ}
local notation "D" => Fin (m+2)
local notation "V" => EuclideanSpace ℝ D
local notation "J" => Option (Option (Fin (m+1)))

abbrev Nodes (m : ℕ) := (Bool × Fin (m+2)) ⊕ (Bool ⊕ Option (Option (Fin (m+1))))
def scale : Bool → ℝ := fun b => if b then 1 else 1/16
def ray (b : Bool) (i : D) : Nodes m := .inl (b,i)
def pole (b : Bool) : Nodes m := .inr (.inl b)
def core (j : J) : Nodes m := .inr (.inr j)

def loc (ε : ℝ) : Nodes m → V
  | .inl (b,i) => EuclideanSpace.single i (scale b)
  | .inr (.inl b) => EuclideanSpace.single (if b then 0 else (0 : Fin (m+1)).succ) (11/16)
  | .inr (.inr j) => vertex ε j

def ord {α : Type} [Fintype α] (i : α) : ℕ := (Fintype.equivFin α i).val

theorem ord_lt {α : Type} [Fintype α] (i : α) : ord i < Fintype.card α :=
  (Fintype.equivFin α i).isLt

theorem ord_inj {α : Type} [Fintype α] : Function.Injective (ord (α:=α)) :=
  fun _ _ h => (Fintype.equivFin α).injective (Fin.ext h)

def priority : Nodes m → ℕ
  | .inl i => ord i
  | .inr (.inl b) => Fintype.card (Bool × D) + ord b
  | .inr (.inr j) => Fintype.card (Bool × D) + Fintype.card Bool + ord j

theorem pri_inj : Function.Injective (priority (m:=m)) := by
  rintro (a|b|c) (d|e|f) h <;> simp only [priority,Sum.inl.injEq,Sum.inr.injEq,
    Nat.add_right_inj] at h ⊢
  all_goals first | exact ord_inj h | skip
  all_goals try have := ord_lt a
  all_goals try have := ord_lt b
  all_goals try have := ord_lt d
  all_goals try have := ord_lt e
  all_goals omega

def layer (m : ℕ) (ε : ℝ) := net (loc (m:=m) ε) priority
def seed (m : ℕ) : Finset (Nodes m) := univ.image core

theorem seed_legal {ε : ℝ} (hε : 0 < ε) :
    Legal (loc ε) priority (seed m) := by
  intro w hw hn i hi
  rcases i with i|b|j
  · exact hn _ (by simp [seed,core])
  · exact hn _ (by simp [seed,core])
  have ho (a : Bool × D) : w (.inl a) = 0 :=
    hi _ (by simp only [priority]; have := ord_lt a; omega)
  have hp (b : Bool) : w (.inr (.inl b)) = 0 :=
    hi _ (by simp only [priority]; have := ord_lt b; omega)
  have hs : ∑ k : J, w (core k) = 0 := by
    simpa [Fintype.sum_sum_type,ho,hp,core] using hw.1
  have he : ∑ k : J, w (core k) • vertex ε k = 0 := by
    simpa [Fintype.sum_sum_type,ho,hp,core,loc] using hw.2
  exact le_of_eq ((independent hε).eq_zero_of_sum_eq_zero
    (w:=fun k => w (core k)) hs he j (mem_univ _)).symm

theorem seed_face {ε : ℝ} (hε : 0 < ε) :
    (univ : Finset J).image (vertex ε) ∈ (layer m ε).faces := by
  letI : DecidableEq V := fun _ _ => Classical.propDecidable _
  have h := (seed_legal (m:=m) hε).mem (univ_nonempty.image core)
  rw [seed,image_image] at h
  convert h using 1
  · rfl
  ext x
  simp only [mem_image,Function.comp_apply,core,loc]

theorem seed_hull (m : ℕ) (ε : ℝ) :
    convexHull ℝ (↑(univ.image (vertex (m:=m) ε)) : Set (EuclideanSpace ℝ (Fin (m+2)))) = thin m ε := by
  simp [thin]

end RitzPk.CornerV5.Placing
