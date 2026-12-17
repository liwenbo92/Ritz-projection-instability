import RitzPk.PlaceV5Energy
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
variable {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32)

local notation "I" => Option (Option D)
def axis (r : ℝ) (i : D) : V := EuclideanSpace.single i r
def ap (r : ℝ) : I → V
  | none => 0
  | some none => r • top m
  | some (some i) => axis r i

def capPri : I → ℕ
  | none => m+3
  | some none => m+2
  | some (some i) => i.val

theorem cap_inj : Function.Injective (capPri (m:=m)) := by
  rintro (_|(_|i)) (_|(_|j)) h <;> simp [capPri] at h ⊢ <;> omega

def cap (m : ℕ) (r : ℝ) := net (ap (m:=m) r) capPri
def sector (i : D) := (univ : Finset I).erase (some (some i))
def roof (m : ℕ) (r : ℝ) : Set (E (m+2)) := {x | (∀ j, 0 ≤ x j) ∧ height x ≤ r}

theorem sector_legal {r : ℝ} (hr : 0 < r) (i : D) : Legal (ap r) capPri (sector i) := by
  intro w hw hn j hj
  have hs := hw.1
  have hv := hw.2
  simp only [Fintype.sum_option,ap,smul_zero,zero_add] at hs hv
  have he (k : D) : w (some none) * top m k + w (some (some k)) = 0 := by
    have h := congrArg (fun x : V => x k) hv
    simp [axis,Pi.single_apply,mul_ite] at h
    apply mul_right_cancel₀ hr.ne'
    linarith
  have hh : w (some none) ≤ 0 := by
    by_contra! h
    linarith [mul_pos h (top_positive m i),he i,hn (some (some i)) (by simp [sector])]
  have hz (h : ∀ k : D, w (some (some k)) = 0) : w (some none) = 0 :=
    (mul_eq_zero.mp (show w (some none) * top m i = 0 by linarith [he i,h i])).resolve_right
      (top_positive m i).ne'
  rcases j with _|(_|k)
  · have h (k : D) : w (some (some k)) = 0 := hj _ (by simp [capPri]; omega)
    simp [h,hz h] at hs
    exact hs.ge
  · exact (hz (fun k => hj _ (by simp [capPri]))).ge
  linarith [he k,mul_nonpos_of_nonpos_of_nonneg hh (top_positive m k).le]

theorem convex_roof (m : ℕ) (r : ℝ) : Convex ℝ (roof m r) := by
  rintro x ⟨hx,lx⟩ y ⟨hy,ly⟩ a b ha hb h
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)),?_⟩
  rw [show height (a • x + b • y) = a * height x + b * height y by
    simp [height,sum_add_distrib,mul_sum]]
  nlinarith [mul_le_mul_of_nonneg_left lx ha,mul_le_mul_of_nonneg_left ly hb,
    congrArg (fun t => t*r) h]

theorem radial_sum (r : ℝ) (x : V) : ∑ i, x i • axis r i = r • x := by
  ext j
  simp [axis,Pi.single_apply,ite_mul,mul_comm]

theorem roof_span (m : ℕ) {r : ℝ} (hr : 0 < r) :
    (cap m r).space = roof m r := by
  rw [cap,space _ cap_inj]
  refine Set.Subset.antisymm (convexHull_min (Set.range_subset_iff.mpr ?_) (convex_roof m r)) ?_
  · rintro (_|(_|i))
    · simp [ap,roof,height,hr.le]
    · exact ⟨fun i => mul_nonneg hr.le (top_positive m i).le,by
        rw [ap,scale_height,top_height,mul_one]⟩
    exact ⟨fun j => by simp [ap,axis]; split <;> simp [hr.le],
      (single_height _ _).le⟩
  rintro x ⟨hx,ht⟩
  let w : Option (Option (Fin (m+2))) → ℝ
    | none => 1 - height x / r
    | some none => 0
    | some (some i) => x i / r
  have hp (i : Option (Option (Fin (m+2)))) : 0 ≤ w i := by
    rcases i with _|(_|i)
    · exact sub_nonneg.mpr ((div_le_one hr).mpr ht)
    · exact le_rfl
    exact div_nonneg (hx _) hr.le
  have hs : ∑ i, w i = 1 := by simp [Fintype.sum_option,w,← sum_div,height]
  have he : ∑ i, w i • ap r i = x := by
    simp only [Fintype.sum_option,w,ap,smul_zero,zero_smul,zero_add,div_eq_inv_mul,
      mul_smul,← smul_sum,radial_sum,inv_smul_smul₀ hr.ne']
  rw [← he]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => hp i) hs
    (fun i _ => subset_convexHull ℝ _ ⟨i,rfl⟩)

end RitzPk.CornerV5.Placing
