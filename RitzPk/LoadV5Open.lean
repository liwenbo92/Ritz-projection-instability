import RitzPk.LoadV5Formula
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

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
variable {ε : ℝ}

local notation "C" => _root_.Geometry.SimplicialComplex ℝ V
variable {r : ℝ} {K L : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (m+2)))}

def level (i : D) : V →L[ℝ] ℝ :=
  (top m i)⁻¹ • (PiLp.proj (𝕜:=ℝ) 2 (fun _ : D => ℝ) i)

theorem level_eq (i : D) (x : V) : level i x = x i / top m i := by
  rw [div_eq_inv_mul]
  rfl

def ridge (k : D) := (1/8 : ℝ) • top m + axis (23/32) k

theorem ridge_eq {i k : D} (hi : i ≠ k) : level i (ridge k) = 1/8 := by
  rw [level_eq]
  simp [ridge,axis,hi,(top_positive m i).ne']

def room (k j : D) : Set V :=
  {x | (∀ i, 0 < x i) ∧ 1/16 < height x ∧ height x < 1 ∧
    amount x < x k ∧ level j x < amount x}

theorem room_open (k j : D) : IsOpen (room k j) := by
  have hh : Continuous (height (m:=m)) := by unfold height; fun_prop
  have ha : Continuous (amount (m:=m)) := by unfold amount; fun_prop
  simp only [room,Set.setOf_and,Set.setOf_forall]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)).inter
    ((isOpen_lt continuous_const hh).inter ((isOpen_lt hh continuous_const).inter
      ((isOpen_lt ha (by fun_prop)).inter (isOpen_lt (level j).continuous ha))))

theorem ridge_in {k j : D} (hj : j ≠ k) : ridge k ∈ room k j := by
  have h : height (ridge k) = 27/32 := by
    unfold ridge
    rw [show ∀ x y : V, height (x+y) = height x + height y from
      fun x y => by simp [height,sum_add_distrib],scale_height,axis,single_height,top_height]
    norm_num
  have he : amount (ridge k) = 1/2 := by rw [amount,h]; norm_num
  refine ⟨fun i => ?_,by linarith,by linarith,?_,by rw [ridge_eq hj,he]; norm_num⟩
  · simp [ridge,axis]
    split <;> linarith [top_positive m i]
  rw [he]
  simp [ridge,axis]
  linarith [top_positive m k]

theorem two_others (hm : 0 < m) (k : D) : ∃ j l : D, j ≠ k ∧ l ≠ k ∧ j ≠ l := by
  obtain ⟨j,hj⟩ := exists_ne k
  obtain ⟨l,hl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({k,j} : Finset D).card < (univ : Finset D).card by
      simp [Ne.symm hj]; omega)
  simp at hl
  exact ⟨j,l,hj,hl.1,Ne.symm hl.2⟩

def hat (m : ℕ) (ε : ℝ) := physicalNodalInterpolant (layer m ε) (datum 1 0)

theorem contact (hm : 0 < m) (he : 0 < ε) (hu : ε ≤ 11/32)
    {k j : D} (hl : Last k) {x : V} (hx : x ∈ room k j) :
    (∃ i : D, i ≠ k ∧ hat m ε x = level i x) ∧
    (∀ i, hat m ε x ≤ level i x) ∧
    ∀ u v, physicalNodalInterpolant (layer m ε) (datum u v) x = hat m ε x * u := by
  obtain ⟨hp,ht,hb,hk,hj⟩ := hx
  obtain ⟨i,_,hi⟩ := exists_min_image (univ : Finset D) (fun l => level l x) univ_nonempty
  have ha : level i x < amount x := lt_of_le_of_lt (hi j (mem_univ _)) hj
  have hik : i ≠ k := by
    rintro rfl
    have hu' : top m i ≤ 1 := (single_le_sum (f:=fun j => top m j)
      (fun j _ => (top_positive m j).le) (mem_univ i)).trans_eq (top_height m)
    rw [level_eq] at ha
    exact (div_lt_iff₀ (top_positive m i)).mp (ha.trans hk) |>.not_ge
      (mul_le_of_le_one_right (hp _).le hu')
  have h := formula hm he hu hl (inside hp ht hb)
    (show 0 ≤ level i x by rw [level_eq]; exact div_nonneg (hp _).le (top_positive m i).le)
    ha.le hk.le (fun l => (le_div_iff₀ (top_positive m l)).mp
      (by rw [← level_eq]; exact hi l (mem_univ _)))
    ⟨i,by rw [level_eq,div_mul_cancel₀ _ (top_positive m i).ne']⟩
  have h1 : hat m ε x = level i x := by simpa [hat] using h 1 0
  rw [h1]
  exact ⟨⟨i,hik,rfl⟩,fun l => hi l (mem_univ _),h⟩

end RitzPk.CornerV5.Placing
