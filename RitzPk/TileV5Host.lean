import RitzPk.TileV5Grid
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

open RitzMain.Analysis.ScaleSelection
open scoped Pointwise
variable {a b κ : ℝ}

def localMesh (m : ℕ) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32) (n : ℕ) :=
  boxed (unit (stack m he hu n)) (unit_finite _) (unit_space _)

theorem meshes (m : ℕ) (he : 0 < ε) (hu : ε ≤ 11/32) :
    ∃ a b κ : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧ ∀ n p : ℕ,
      ∃ M : BoundaryFittedMesh (box (m+2)), Hosts (unit (stack m he hu n)) M.complex (dyadic p) ∧
        M.ShapeBound κ ∧ a*dyadic p*(1/16)^n ≤ M.minDiameter ∧ M.maxDiameter ≤ b*dyadic p := by
  obtain ⟨a,b,k,ha,hb,hk,h⟩ := stack_bounds m he hu
  obtain ⟨u,v,l,hup,hv,hl,h'⟩ := finite_bounds (K:=outside m) (finite _ _)
  refine ⟨min a u,max b v,max k l,lt_min ha hup,lt_max_of_lt_left hb,lt_max_of_lt_left hk,?_⟩
  intro n p
  let B := stack m he hu n
  have hf : bounds (unit B) (min a u * (1/16)^n) (max b v) (max k l) := by
    rintro t (ht|ht) hc
    · obtain ⟨h1,h2,h3,h4⟩ := h n t ht hc
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans h1,
        h2.trans (le_max_left _ _),h3,h4.trans (le_max_left _ _)⟩
    obtain ⟨h1,h2,h3,h4⟩ := h' t ht hc
    exact ⟨(mul_le_of_le_one_right (le_min ha.le hup.le)
      (pow_le_one₀ (by norm_num) (by norm_num))).trans ((min_le_right _ _).trans h1),
      h2.trans (le_max_right _ _),h3,h4.trans (le_max_right _ _)⟩
  obtain ⟨L,hf,hs,hb',hhost⟩ := grid (unit_finite B) (unit_space B) hf p
  let M := boxed L hf hs
  rw [mul_right_comm (min a u) _ (dyadic p)] at hb'
  have hdiam := M.diameter_extrema_bounds ⟨_,center_inside _⟩ (min a u*dyadic p*(1/16)^n)
    (max b v * dyadic p) (fun t =>
      let hh := hb' _ t.property.1 t.property.2
      ⟨hh.1,hh.2.1⟩)
  exact ⟨M,hhost,fun t => (hb' _ t.property.1 t.property.2).2.2,hdiam.2⟩

theorem inner_included (B : Block m) {M : BoundaryFittedMesh (box (m+2))}
    (hh : Hosts (unit B) M.complex r) : included (fitted B) M r :=
  fun s => hh.embed _ (Or.inl s.property.1)

theorem root_inside (m : ℕ) : top m ∈ box (m+2) := by
  intro i
  obtain ⟨j,hj⟩ := exists_ne i
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun j => top m j)
    (subset_univ ({i,j} : Finset (Fin (m+2)))) (fun j _ _ => (top_positive m j).le)
  rw [sum_pair (Ne.symm hj),show ∑ i, top m i = 1 from top_height m] at h
  exact ⟨top_positive m i,by linarith [top_positive m j]⟩

theorem mark_inside (m n : ℕ) : mark m n ∈ box (m+2) :=
  box_scale (by positivity : (0:ℝ)<(1/16:ℝ)^n) (pow_le_one₀ (by norm_num) (by norm_num))
    _ (root_inside m)

theorem mark_height (m n : ℕ) : height (mark m n) = (1/16)^n := by
  rw [mark,scale_height,top_height,mul_one]

theorem cavity_box (m : ℕ) : (cavity m : Set (E (m+2))) ⊆ box (m+2) := by
  intro x hx i
  obtain ⟨h,ht⟩ := strict_roof hx
  exact ⟨h i,lt_of_le_of_lt (single_le_sum (f:=fun j => x j)
    (fun j _ => (h j).le) (mem_univ i)) ht⟩

end RitzPk.CornerV5.Placing
