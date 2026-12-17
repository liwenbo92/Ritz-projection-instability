import RitzPk.SeamV9Cube
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Seams
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public
open scoped Classical Topology NNReal

def point (r : ℝ) : V :=
  WithLp.toLp 2 (fun i => if i = 0 then 1/2 else if i = 1 then r else 0)

variable {ε : ℝ} (hε : 0 < ε) (hu : ε < 1)
include hε hu

theorem inside : shear ε '' body = body := by
  have hb : body ⊆ box := fun _ hx i => Ioo_subset_Icc_self (hx i)
  have aux (x : V) (hx : x ∈ box) : shear ε x ∈ body ↔ x ∈ body := by
    apply forall_congr'
    intro i
    rw [coord]
    by_cases h : i = 0
    · subst i
      rw [if_pos rfl]
      obtain ⟨u,v,w⟩ := scalar hε hu (hx 0)
      simp only [mem_Ioo,lt_iff_le_and_ne, u.1,u.2,(hx 0).1,(hx 0).2,
        Ne, w]
      simp only [eq_comm (a := (0 : ℝ)),v]
    rw [if_neg h]
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (aux x (hb hx)).mpr hx
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (onto_cube hε hu).symm.subset (hb hy)
  exact ⟨x,(aux x hx).mp hy,rfl⟩

theorem cube_example :
    BijOn (shear ε) box box ∧ shear ε '' body = body ∧
    (∀ j (a : V), (∀ i, a i = 0 ∨ a i = 1) → shear ε '' side j a = side j a) ∧
    (∀ x ∈ box, ∀ y ∈ box, dist (shear ε x-x) (shear ε y-y) ≤ ε*dist x y) ∧
    ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧ r < η ∧ point r ∈ box \ body ∧
      dist (shear ε (point r)) (point r) = ε/4 ∧
      ε*infDist (point r) (side 0 0) < dist (shear ε (point r)) (point r) := by
  refine ⟨⟨mapsTo_iff_image_subset.mpr (onto_cube hε hu).subset,?_,
    (onto_cube hε hu).symm.subset⟩,inside hε hu,edge_image hε hu,
    fun _ hx _ hy => lips hε hx hy,?_⟩
  · intro x hx y hy he
    have h := lower hε hx hy
    rw [he,dist_self] at h
    by_contra hn
    exact (mul_pos (sub_pos.mpr hu) (dist_pos.mpr hn)).not_ge h
  intro η hη
  let r := min (η/2) (1/8)
  have hr : 0 < r := by unfold r; positivity
  have ha : r ≤ 1/8 := min_le_right _ _
  have hm : point 0 ∈ side 0 0 := by
    constructor
    · intro i; fin_cases i <;> norm_num [point]
    intro i hi; simp [point,hi]
  have hd : dist (point r) (point 0) = r := by
    have e : point r - point 0 = EuclideanSpace.single 1 r := by
      ext i; fin_cases i <;> simp [point]
    rw [dist_eq_norm,e,PiLp.norm_single,Real.norm_eq_abs,abs_of_pos hr]
  have he : dist (shear ε (point r)) (point r) = ε/4 := by
    rw [shear,dist_eq_norm,add_sub_cancel_left,PiLp.norm_single,Real.norm_eq_abs]
    have h : point r 0 = 1/2 := rfl
    rw [h,abs_of_pos (by norm_num; positivity)]
    ring
  refine ⟨r,hr,(min_le_left _ _).trans_lt (half_lt_self hη),⟨?_,?_⟩,he,?_⟩
  · intro i
    fin_cases i <;> norm_num [point]
    constructor <;> linarith
  · intro hn
    have hn' := hn 2
    exact (lt_irrefl (0:ℝ)) hn'.1
  rw [he]
  have h := infDist_le_dist_of_mem (x := point r) hm
  rw [hd] at h
  nlinarith

end RitzPk.FitV9.Seams
end
