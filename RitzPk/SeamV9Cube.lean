import RitzPk.SeamV9Extension
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Seams
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public
open scoped Classical Topology NNReal

abbrev V := E 3
def box : Set V := {x | ∀ i, x i ∈ Icc (0:ℝ) 1}
def body : Set V := {x | ∀ i, x i ∈ Ioo (0:ℝ) 1}
def side (j : Fin 3) (a : V) : Set V := {x | x ∈ box ∧ ∀ i, i ≠ j → x i = a i}
def shear (ε : ℝ) (x : V) : V := x + EuclideanSpace.single 0 (ε*x 0*(1-x 0))

theorem coord (ε : ℝ) (x : V) (i : Fin 3) :
    shear ε x i = if i = 0 then x 0 + ε*x 0*(1-x 0) else x i := by
  by_cases h : i = 0
  · subst i; simp [shear]
  simp [shear,h]

variable {ε : ℝ} (hε : 0 < ε) (hu : ε < 1)
include hε
theorem lips {x y : V} (hx : x ∈ box) (hy : y ∈ box) :
    dist (shear ε x-x) (shear ε y-y) ≤ ε*dist x y := by
  rw [shear,shear,add_sub_cancel_left,add_sub_cancel_left,PiLp.dist_single_same,Real.dist_eq,
    show ε*x 0*(1-x 0)-ε*y 0*(1-y 0) = ε*((x 0-y 0)*(1-x 0-y 0)) by ring,
    abs_mul,abs_mul,abs_of_pos hε]
  have h : |1-x 0-y 0| ≤ 1 := by
    obtain ⟨u,v⟩ := hx 0
    obtain ⟨s,t⟩ := hy 0
    rw [abs_le]; constructor <;> linarith
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) h).trans
    (PiLp.norm_apply_le (x-y) 0)) hε.le

theorem lower {x y : V} (hx : x ∈ box) (hy : y ∈ box) :
    (1-ε)*dist x y ≤ dist (shear ε x) (shear ε y) := by
  have h := dist_sub_sub_le (shear ε x) (shear ε x-x) (shear ε y) (shear ε y-y)
  rw [sub_sub_cancel,sub_sub_cancel] at h
  linarith [lips hε hx hy]

include hu
theorem scalar {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    let y := x + ε*x*(1-x)
    y ∈ Icc (0:ℝ) 1 ∧ (y = 0 ↔ x = 0) ∧ (y = 1 ↔ x = 1) := by
  intro y
  obtain ⟨a,b⟩ := h
  have h₁ : x ≤ y := le_add_of_nonneg_right (mul_nonneg (mul_nonneg hε.le a) (sub_nonneg.mpr b))
  have h₂ : 0 < 1-ε*x := sub_pos.mpr ((mul_le_of_le_one_right hε.le b).trans_lt hu)
  have hh : 1-y = (1-x)*(1-ε*x) := by unfold y; ring
  refine ⟨⟨a.trans h₁,by linarith [mul_nonneg (sub_nonneg.mpr b) h₂.le]⟩,
    ⟨fun he => by linarith,fun he => by simp [y,he]⟩,?_,fun he => by simp [y,he]⟩
  intro he
  by_contra hn
  have ht := mul_pos (sub_pos.mpr (lt_of_le_of_ne b hn)) h₂
  linarith

theorem onto_cube : shear ε '' box = box := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩ i
    rw [coord]
    split
    · exact (scalar hε hu (hx 0)).1
    exact hx i
  intro y hy
  let f := fun t : ℝ => t + ε*t*(1-t)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    (show Continuous f by unfold f; fun_prop).continuousOn
    (show y 0 ∈ Icc (f 0) (f 1) by simpa [f] using hy 0)
  let x : V := WithLp.toLp 2 (fun i => if i = 0 then t else y i)
  have hx (i : Fin 3) : x i = if i = 0 then t else y i := rfl
  refine ⟨x,fun i => ?_,?_⟩
  · rw [hx]; split
    · exact ht
    exact hy i
  ext i
  by_cases h : i = 0
  · subst i; simpa [coord,hx,f] using he
  simp [coord,h,hx]

theorem edge_image (j : Fin 3) (a : V) (ha : ∀ i, a i = 0 ∨ a i = 1) :
    shear ε '' side j a = side j a := by
  have he (x : V) (hx : x ∈ box) (i : Fin 3) : shear ε x i = a i ↔ x i = a i := by
    rw [coord]
    split
    · subst i
      rcases ha 0 with h|h
      · rw [h]; exact (scalar hε hu (hx 0)).2.1
      rw [h]; exact (scalar hε hu (hx 0)).2.2
    rfl
  apply Subset.antisymm
  · rintro _ ⟨x,⟨hx,h⟩,rfl⟩
    exact ⟨(onto_cube hε hu).subset (mem_image_of_mem _ hx),fun i hi => (he x hx i).mpr (h i hi)⟩
  rintro y ⟨hy,h⟩
  obtain ⟨x,hx,rfl⟩ := (onto_cube hε hu).symm.subset hy
  exact ⟨x,⟨hx,fun i hi => (he x hx i).mp (h i hi)⟩,rfl⟩
end RitzPk.FitV9.Seams
end
