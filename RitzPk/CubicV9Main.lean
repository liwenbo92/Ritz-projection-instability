import RitzPk.CubicV9Shape
noncomputable section
set_option autoImplicit false
namespace RitzPk.CubicV09
open RitzMain.Analysis.Sobolev Set Metric
open scoped Topology
variable {d : ℕ} (i : Fin d)

open RitzMain.Geometry

theorem injective {s : ℝ} (hs : 0 < s) : Function.Injective (X i s) := by
  intro x y he
  rw [formula,formula] at he
  have h := congrArg (fun z : E d => z i) he
  simp [axis] at h
  have mono : StrictMono (fun t : ℝ => s*t + s^2*t^3) := by
    intro a b hab
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab hs)
      (mul_le_mul_of_nonneg_left ((Odd.strictMono_pow (by decide : Odd 3)) hab).le (sq_nonneg _))
  have hi : x i = y i := mono.injective h
  rw [hi] at he
  exact (smul_right_injective _ hs.ne') (add_right_cancel he)

theorem example_9_2 {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) :
    let T := X i s '' simplex d
    Function.Injective (X i s) ∧ Bornology.IsBounded T ∧
    s ≤ diam T ∧ diam T ≤ 4*s ∧ diam T ≤ 8*d*physicalInradius T ∧
    ∀ x ∈ simplex d, ‖iteratedFDeriv ℝ 2 (X i s) x‖ ≤ 6*s^2 ∧
      ‖iteratedFDeriv ℝ 3 (X i s) x‖ = 6*s^2 := by
  letI : NeZero d := ⟨(Fin.pos i).ne'⟩
  let T := X i s '' simplex d
  have hb : Bornology.IsBounded T :=
    isBounded_iff_forall_norm_le.mpr ⟨2*s,by rintro _ ⟨x,hx,rfl⟩; exact bound i hs hu hx⟩
  have hd : 0 < (d:ℝ) := by exact_mod_cast Fin.pos i
  have hi : diam T ≤ 4*s := by
    refine diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [bound i hs hu hx,bound i hs hu hy])
  refine ⟨injective i hs,hb,?_,hi,?_,?_⟩
  · have h0 : (0 : E d) ∈ T := ⟨0,by simp [simplex],by simp [formula]⟩
    have h1 : axis i s ∈ T := by
      apply inside i hs
      constructor
      · intro j
        by_cases h : j = i <;> simp [axis,h,hs.le]
      · simp [axis]
    simpa [Real.norm_of_nonneg hs.le] using dist_le_diam_of_mem hb h1 h0
  · obtain ⟨c,hc⟩ := inball i hs
    have hr := le_physicalInradius_of_closedBall hb (by positivity) hc
    have hh := (div_le_iff₀ (by positivity : 0 < (2:ℝ)*d)).mp hr
    exact hi.trans (by linarith)
  intro x hx
  constructor
  · have h := jet i s x 0
    norm_num [Nat.descFactorial,abs_of_nonneg (hx.1 i)] at h
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_left (coord i hx) (sq_nonneg s)]
  · have h := jet i s x 1
    norm_num [Nat.descFactorial] at h
    rw [h,mul_comm]

theorem no_third_power (C : ℝ) (hC : 0 < C) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s < δ ∧
      C * diam (X i s '' simplex d)^3 < ‖iteratedFDeriv ℝ 3 (X i s) 0‖ := by
  obtain ⟨s,hs,hu⟩ := exists_between (show 0 < min 1 (min δ (6/(64*C))) by positivity)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hu
  obtain ⟨h3,h4⟩ := lt_min_iff.mp h2
  obtain ⟨_,_,_,hd,_,h⟩ := example_9_2 i hs h1.le
  refine ⟨s,hs,h1.le,h3,?_⟩
  rw [(h 0 (by simp [simplex])).2]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ diam_nonneg hd 3) hC.le) ?_
  have hh := (lt_div_iff₀ (by positivity : 0 < 64*C)).mp h4
  linarith only [mul_lt_mul_of_pos_right hh (pow_pos hs 2)]

end RitzPk.CubicV09
