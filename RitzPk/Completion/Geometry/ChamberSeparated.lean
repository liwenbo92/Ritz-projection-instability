import RitzPk.Completion.Geometry.ChamberAddresses

/-!
# Separation and localization in reference coordinates

Translation by three at the host level separates even two consecutive
absolute levels. The continuing slots follow prefixes of one infinite
word, which also gives a single accumulation point.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Chamber.Digits
open RitzMain.Analysis.ScaleSelection Set Metric Filter
open Transition (Point Cell box scale scale_pos scale_succ scale_dyadic)
open scoped Topology Classical

def hostBox (d m : ℕ) (hm : d+5 ≤ m) : Cell d := box (address d 0 hm true)

theorem scale_add (m b : ℕ) : scale (m+b) = scale m * scale b := by
  unfold scale
  rw [pow_add,Nat.cast_mul]

theorem code_split (d m b : ℕ) (p : Fin d) :
    (code d 0 (m+b) p : ℝ) = scale b * (code d 0 m p : ℝ) + (code d m b p : ℝ) := by
  have he := code_add d 0 m b p
  rw [Nat.zero_add] at he
  unfold scale
  exact_mod_cast he

theorem code_bound (d m b : ℕ) (p : Fin d) :
    (code d m b p : ℝ) + 1 ≤ scale b := by
  have hn : code d m b p + 1 ≤ 2^b := code_lt d m b p
  unfold scale
  exact_mod_cast hn

theorem scaled_host {d m : ℕ} (hm : d+5 ≤ m) {x : Point d}
    (hx : x ∈ hostBox d m hm) (p : Fin d) :
    (code d 0 m p : ℝ) + 3 ≤ scale m * x p ∧
      scale m * x p ≤ (code d 0 m p : ℝ) + 4 := by
  have he : (address d 0 hm true p : ℝ) = (code d 0 m p : ℝ) + 3 := by
    simp [address,extra]
  constructor <;> linarith only [he,(hx p).1,(hx p).2]

/-- Each coordinate separates in the same direction. This uses
the integer tail bound, retaining its last unit for adjacent levels. -/
theorem hostBox_order {d i j : ℕ} (hi : d+5 ≤ i) (hj : d+5 ≤ j)
    (hij : i < j) {x y : Point d} (hx : x ∈ hostBox d i hi)
    (hy : y ∈ hostBox d j hj) (p : Fin d) : y p < x p := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hij.le
  have hb : 2 ≤ scale b := by
    cases b with
    | zero => omega
    | succ b =>
      have h : 1 ≤ scale b := by
        have hn : 1 ≤ (2^b : ℕ) := Transition.count_pos b
        unfold scale
        exact_mod_cast hn
      rw [scale_succ]
      linarith only [h]
  have hl := mul_le_mul_of_nonneg_left (scaled_host hi hx p).1 (scale_pos b).le
  have hu := (scaled_host hj hy p).2
  rw [code_split] at hu
  rw [mul_add,← mul_assoc (scale b) (scale i),mul_comm (scale b) (scale i),
    ← scale_add] at hl
  apply (mul_lt_mul_iff_right₀ (scale_pos (i+b))).mp
  linarith only [hu,hl,hb,code_bound d i b p]

theorem hostBox_disjoint {d i j : ℕ} (hd : 0 < d) (hi : d+5 ≤ i) (hj : d+5 ≤ j)
    (hne : i ≠ j) : Disjoint (hostBox d i hi) (hostBox d j hj) := by
  apply disjoint_left.mpr
  intro x hx hy
  let p : Fin d := ⟨0,hd⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact (lt_irrefl _ (hostBox_order hi hj h hx hy p))
  · exact (lt_irrefl _ (hostBox_order hj hi h hy hx p))

def limitPoint (d : ℕ) : Point d :=
  fun p => sSup (range (fun m : ℕ => position d m false p))

theorem position_scaled (d m : ℕ) (p : Fin d) :
    scale m * position d m false p = (code d 0 m p : ℝ) := by
  simp only [position,show extra false = 0 by rfl,Nat.cast_zero,add_zero]
  field_simp [(scale_pos m).ne']

theorem later_position {m n : ℕ} (hmn : m ≤ n) {d : ℕ} (p : Fin d) :
    (code d 0 m p : ℝ) ≤ scale m * position d n false p ∧
    scale m * position d n false p ≤ (code d 0 m p : ℝ) + 1 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hmn
  have h : scale b * (scale m * position d (m+b) false p) =
      scale b * (code d 0 m p : ℝ) + (code d m b p : ℝ) := by
    rw [← mul_assoc,mul_comm (scale b),← scale_add,position_scaled,code_split]
  have ht : 0 ≤ (code d m b p : ℝ) := Nat.cast_nonneg _
  constructor <;> apply (mul_le_mul_iff_right₀ (scale_pos b)).mp <;>
    linarith only [h,ht,code_bound d m b p]

theorem position_mono (d : ℕ) (p : Fin d) :
    Monotone (fun m => position d m false p) := by
  intro m n hmn
  apply (mul_le_mul_iff_right₀ (scale_pos m)).mp
  rw [position_scaled]
  exact (later_position hmn p).1

theorem limit_bounds (d m : ℕ) (p : Fin d) :
    (code d 0 m p : ℝ) ≤ scale m * limitPoint d p ∧
    scale m * limitPoint d p ≤ (code d 0 m p : ℝ) + 1 := by
  let V := range (fun n : ℕ => position d n false p)
  have hu : position d m false p + dyadic m ∈ upperBounds V := by
    rintro _ ⟨n,rfl⟩
    apply (mul_le_mul_iff_right₀ (scale_pos m)).mp
    rw [mul_add,position_scaled d m,scale_dyadic]
    exact (mul_le_mul_of_nonneg_left (position_mono d p (le_max_right m n))
      (scale_pos m).le).trans (later_position (le_max_left m n) p).2
  have hmem : position d m false p ∈ V := ⟨m,rfl⟩
  constructor
  · rw [← position_scaled]
    exact mul_le_mul_of_nonneg_left (le_csSup (show BddAbove V from ⟨_,hu⟩) hmem)
      (scale_pos m).le
  · have hle := csSup_le (show V.Nonempty from ⟨_,hmem⟩) hu
    have h := mul_le_mul_of_nonneg_left hle (scale_pos m).le
    rw [mul_add,position_scaled d m,scale_dyadic] at h
    exact h

theorem limitPoint_mem {d m : ℕ} (hm : d+5 ≤ m) :
    limitPoint d ∈ box (address d 0 hm false) := by
  intro p
  have he : (address d 0 hm false p : ℝ) = (code d 0 m p : ℝ) := by
    simp [address,extra]
  rw [he]
  exact limit_bounds d m p

theorem limitPoint_inside (d : ℕ) : limitPoint d ∈ interior (base d) :=
  ((deep d 0 le_rfl false _ (limitPoint_mem le_rfl)).mono (by norm_num : (4:ℝ) ≤ 8)).inside

theorem limitPoint_notMem {d m : ℕ} (hd : 0 < d) (hm : d+5 ≤ m) :
    limitPoint d ∉ hostBox d m hm :=
  fun hx => disjoint_left.mp (disjoint 0 hd hm) (limitPoint_mem hm) hx

theorem hostBox_dist {d m : ℕ} (hm : d+5 ≤ m) {x : Point d}
    (hx : x ∈ hostBox d m hm) : dist x (limitPoint d) ≤ 4 * dyadic m := by
  apply (dist_pi_le_iff (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (dyadic_pos m).le)).mpr
  intro p
  obtain ⟨hl,hu⟩ := scaled_host hm hx p
  obtain ⟨ha,hb⟩ := limit_bounds d m p
  rw [Real.dist_eq,abs_le]
  constructor <;> apply (mul_le_mul_iff_right₀ (scale_pos m)).mp <;>
    linarith only [hl,hu,ha,hb,scale_dyadic m]

theorem locallyFiniteOff {d : ℕ} (level : ℕ → ℕ) (hlevel : ∀ j, d+5 ≤ level j)
    (hinj : Function.Injective level) (x : Point d) (hx : x ≠ limitPoint d) :
    ∃ U : Cell d, IsOpen U ∧ x ∈ U ∧
      {j : ℕ | ∃ y ∈ U, y ∈ hostBox d (level j) (hlevel j)}.Finite := by
  have hd : 0 < dist x (limitPoint d) / 2 := half_pos (dist_pos.mpr hx)
  have ht : Tendsto (fun m => 4 * dyadic m) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul 4
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hd))
  refine ⟨ball x (dist x (limitPoint d) / 2),isOpen_ball,mem_ball_self hd,?_⟩
  have hfin : (level ⁻¹' Set.Iio N).Finite :=
    Set.Finite.preimage hinj.injOn (Set.finite_Iio N)
  apply hfin.subset
  rintro j ⟨y,hy,hb⟩
  change level j < N
  by_contra! h
  have hxy := mem_ball.mp hy
  rw [dist_comm] at hxy
  linarith only [dist_triangle x y (limitPoint d),hxy,hostBox_dist (hlevel j) hb,hN _ h]

end RitzPk.Completion.Geometry.Chamber.Digits
