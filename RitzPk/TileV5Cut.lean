import RitzPk.TileV5Bits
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

def cut (m : ℕ) := {x ∈ cube m 1 | 1 ≤ height x}

theorem convex_cube (m : ℕ) (a : ℝ) : Convex ℝ (cube m a) := by
  intro x hx y hy s t hs ht h i
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg hs (hx i).1) (mul_nonneg ht (hy i).1),
    by nlinarith [mul_le_mul_of_nonneg_left (hx i).2 hs,
      mul_le_mul_of_nonneg_left (hy i).2 ht,congrArg (fun z => z*a) h]⟩

theorem convex_cut (m : ℕ) : Convex ℝ (cut m) := by
  intro x hx y hy s t hs ht h
  refine ⟨convex_cube m 1 hx.1 hy.1 hs ht h,?_⟩
  rw [show height (s • x + t • y) = s*height x+t*height y by
    simp [height,mul_sum,sum_add_distrib]]
  nlinarith [mul_le_mul_of_nonneg_left hx.2 hs,mul_le_mul_of_nonneg_left hy.2 ht]

theorem radial_cut {x : V} (hx : x ∈ cut m) :
    x ∈ convexHull ℝ (bits m) := by
  have h := cube_hull hx.1
  rw [convexHull_insert (show (bits m).Nonempty from ⟨_,axis_bit 0⟩),mem_convexJoin] at h
  obtain ⟨_,rfl : _ = (0 : V),y,hy,a,b,ha,hb,hab,he⟩ := h
  rw [smul_zero,zero_add] at he
  subst x
  have ht := hx.2
  rw [scale_height] at ht
  have hb' : 0 < b := lt_of_le_of_ne hb (by intro he; rw [← he] at ht; linarith)
  have hl : 1 ≤ height y := by
    by_contra! hu
    nlinarith
  have hp : 0 < height y := by linarith
  have hz : (height y)⁻¹ • y ∈ convexHull ℝ (bits m) := by
    let z := (height y)⁻¹ • y
    have hn (i : D) : 0 ≤ z i := mul_nonneg (inv_nonneg.mpr hp.le)
      (nonneg_of_mul_nonneg_right (show 0 ≤ b*y i from (hx.1 i).1) hb')
    have hh : height z = 1 := by rw [scale_height,inv_mul_cancel₀ hp.ne']
    have hu := (convex_convexHull ℝ (bits m)).sum_mem (fun i _ => hn i) hh
      (fun i _ => subset_convexHull ℝ _ (axis_bit i))
    rw [radial_sum,one_smul] at hu
    exact hu
  have hc : b ∈ segment ℝ (height y)⁻¹ (1:ℝ) := by
    rw [segment_eq_Icc (inv_le_one_of_one_le₀ hl)]
    exact ⟨(inv_le_iff_one_le_mul₀ hp).mpr (by linarith),by linarith⟩
  obtain ⟨s,t,hs,ht,hst,he⟩ := hc
  rw [← he,smul_eq_mul,smul_eq_mul,mul_one,add_smul,mul_smul]
  exact convex_convexHull ℝ _ hz hy hs ht hst

def corners (m : ℕ) : Option (bits m) → E (m+2)
  | none => top m
  | some x => x.val

def order (m : ℕ) : Option (bits m) → ℕ
  | none => Fintype.card (bits m)
  | some x => ord x

theorem order_inj (m : ℕ) : Function.Injective (order m) := by
  rintro (_|i) (_|j) h
  · rfl
  · exact ((ord_lt j).ne h.symm).elim
  · exact ((ord_lt i).ne h).elim
  exact congrArg some (ord_inj h)

def outside (m : ℕ) := net (corners m) (order m)

theorem outside_space (m : ℕ) : (outside m).space = cut m := by
  rw [outside,space _ (order_inj _)]
  refine Set.Subset.antisymm (convexHull_min (Set.range_subset_iff.mpr ?_) (convex_cut m)) ?_
  · rintro (_|x)
    · exact ⟨fun i => ⟨(top_positive m i).le,(single_le_sum (f:=fun j => top m j)
        (fun j _ => (top_positive m j).le) (mem_univ i)).trans_eq (top_height m)⟩,
        (top_height m).ge⟩
    refine ⟨fun i => ?_,bit_height x.property⟩
    rcases x.property.1 i with h|h <;> simp [corners,h]
  exact fun x hx => convexHull_mono (t:=Set.range (corners m)) (s:=bits m) (fun y hy => ⟨some ⟨y,hy⟩,rfl⟩) (radial_cut hx)

end RitzPk.CornerV5.Placing
