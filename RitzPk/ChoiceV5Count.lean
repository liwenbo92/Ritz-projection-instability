import RitzPk.ClusterV5Result
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace RitzPk.AffineInterior.Selection
open Finset Filter
open scoped Classical Topology
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def width (j : ℕ) := (j+1)*(j+2)
theorem pos (j : ℕ) : 0 < width j := by unfold width; positivity
abbrev Code := ∀ j : ℕ, Fin (width j)
abbrev Prefix (n : ℕ) := ∀ j : Fin n, Fin (width j.val)
instance (j : ℕ) : NeZero (width j) := ⟨(pos j).ne'⟩

theorem fractions (n : ℕ) :
    ∑ j : Fin n, (width j.val : ℝ)⁻¹ = 1 - ((n:ℝ)+1)⁻¹ := by
  rw [← Finset.sum_range (fun j => (width j : ℝ)⁻¹)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    simp only [width,Nat.cast_mul,Nat.cast_succ]
    field_simp
    ring

theorem thin_set {n : ℕ} (j : Fin n) (s : Finset (Prefix n))
    (hs : ∀ a ∈ s, ∀ b ∈ s, (∀ i, i ≠ j → a i = b i) → a = b) :
    (s.card : ℝ) ≤ Fintype.card (Prefix n) * (width j.val : ℝ)⁻¹ := by
  let f := fun p : s × Fin (width j.val) => Function.update (β:=fun i : Fin n => Fin (width i.val))
    p.1.val j p.2
  have hf : Function.Injective f := by
    rintro ⟨⟨a,ha⟩,u⟩ ⟨⟨b,hb⟩,v⟩ he
    have hab := hs a ha b hb fun i hi => by
      simpa [f,hi] using congrFun he i
    have huv : u = v := by simpa [f] using congrFun he j
    subst b v
    rfl
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at h
  rw [← div_eq_mul_inv,le_div_iff₀ (by exact_mod_cast pos j.val)]
  exact_mod_cast h

theorem outside {n : ℕ} (s : Fin n → Finset (Prefix n))
    (hs : ∀ j, ∀ a ∈ s j, ∀ b ∈ s j, (∀ i, i ≠ j → a i = b i) → a = b) :
    ∃ a : Prefix n, ∀ j, a ∉ s j := by
  by_contra! h
  let q : ℝ := Fintype.card (Prefix n)
  have hq : 0 < q := by unfold q; exact_mod_cast Fintype.card_pos (α:=Prefix n)
  have hu : univ.biUnion s = univ := by
    apply eq_univ_of_forall
    intro a
    obtain ⟨j,hj⟩ := h a
    exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
  have hcard := card_biUnion_le (s:=univ) (t:=s)
  rw [hu,card_univ] at hcard
  have hle : q ≤ ∑ j, ((s j).card : ℝ) := by unfold q; exact_mod_cast hcard
  have ht := hle.trans (sum_le_sum fun j _ => thin_set j (s j) (hs j))
  rw [← mul_sum,fractions] at ht
  exact (mul_lt_of_lt_one_right hq (by
    have h' : 0 < ((n:ℝ)+1)⁻¹ := by positivity
    linarith : 1 - ((n:ℝ)+1)⁻¹ < 1)).not_ge ht

end RitzPk.AffineInterior.Selection
