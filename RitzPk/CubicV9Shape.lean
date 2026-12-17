import RitzPk.CubicV9Jet
noncomputable section
set_option autoImplicit false
namespace RitzPk.CubicV09
open RitzMain.Analysis.Sobolev Set Metric
open scoped Topology
variable {d : ℕ} (i : Fin d)

open RitzMain.Geometry

def simplex (d : ℕ) := {x : E d | (∀ j, 0 ≤ x j) ∧ ∑ j, x j ≤ 1}

theorem coord {x : E d} (hx : x ∈ simplex d) : x i ≤ 1 :=
  (Finset.single_le_sum (f := fun j => x j) (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

theorem norm_le {x : E d} (hx : x ∈ simplex d) : ‖x‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq,Real.sqrt_le_iff]
  refine ⟨zero_le_one,?_⟩
  rw [one_pow]
  refine le_trans (Finset.sum_le_sum ?_) hx.2
  intro j _
  rw [Real.norm_eq_abs,sq_abs]
  exact pow_le_of_le_one (hx.1 j) (coord j hx) (by decide)

theorem formula (s : ℝ) (x : E d) : X i s x = s • x + s^2 • axis i ((x i)^3) := rfl

theorem bound {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) {x : E d} (hx : x ∈ simplex d) :
    ‖X i s x‖ ≤ 2*s := by
  rw [formula]
  apply le_trans (norm_add_le _ _)
  rw [norm_smul,norm_smul,LinearIsometry.norm_map,Real.norm_of_nonneg hs.le,
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (pow_nonneg (hx.1 i) _)]
  have h := mul_le_of_le_one_right (sq_nonneg s) (pow_le_one₀ (hx.1 i) (coord i hx) (n := 3))
  nlinarith [mul_le_of_le_one_right hs.le (norm_le hx)]

theorem inside {s : ℝ} (hs : 0 < s) :
    {y : E d | (∀ j, 0 ≤ y j) ∧ ∑ j, y j ≤ s} ⊆ X i s '' simplex d := by
  intro y hy
  let f := fun t : ℝ => s*t + s^2*t^3
  have hi : 0 ≤ y i / s := div_nonneg (hy.1 i) hs.le
  obtain ⟨t,⟨ht,ht'⟩,he⟩ := intermediate_value_Icc hi
    (show ContinuousOn f _ from (by unfold f; fun_prop : Continuous f).continuousOn)
    (show y i ∈ Icc (f 0) (f (y i / s)) from
     ⟨by simpa [f] using hy.1 i,by
        unfold f
        rw [mul_div_cancel₀ _ hs.ne']
        exact le_add_of_nonneg_right (by positivity)⟩)
  let x : E d := WithLp.toLp 2 (fun j => if j = i then t else y j / s)
  have hx (j : Fin d) : x j = if j = i then t else y j / s := rfl
  refine ⟨x,⟨fun j => ?_,?_⟩,?_⟩
  · rw [hx]
    split
    · exact ht
    · exact div_nonneg (hy.1 _) hs.le
  · calc
      _ ≤ ∑ j, y j / s := Finset.sum_le_sum (fun j _ => by
        rw [hx]; split
        · subst j; exact ht'
        · exact le_rfl)
      _ ≤ 1 := by rw [← Finset.sum_div]; exact (div_le_one hs).mpr hy.2
  rw [formula]
  ext j
  by_cases h : j = i
  · subst j
    simpa [axis,hx] using (show s*t+s^2*t^3 = y i from he)
  · simp [axis,hx,h]
    exact mul_div_cancel₀ _ hs.ne'

theorem inball {s : ℝ} (hs : 0 < s) :
    ∃ c : E d, closedBall c (s/(2*d)) ⊆ X i s '' simplex d := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast Fin.pos i
  let a : ℝ := s/(2*d)
  let c : E d := WithLp.toLp 2 (fun _ => a)
  refine ⟨c,Subset.trans ?_ (inside i hs)⟩
  intro y hy
  have h (j : Fin d) : |y j - a| ≤ a := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (y-c) j).trans (by rw [← dist_eq_norm]; exact hy)
  refine ⟨fun j => by linarith [(abs_le.mp (h j)).1],?_⟩
  have hsum : ∑ j, y j ≤ ∑ _j : Fin d, 2*a :=
    Finset.sum_le_sum fun j _ => by linarith [(abs_le.mp (h j)).2]
  refine hsum.trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold a
  field_simp
  exact le_rfl

end RitzPk.CubicV09
