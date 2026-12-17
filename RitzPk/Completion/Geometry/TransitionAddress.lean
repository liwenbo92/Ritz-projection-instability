import RitzPk.Completion.Geometry.TransitionComplex

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Transition
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar Set
open RitzMain.Analysis.ScaleSelection
open scoped Classical

variable {d a b k c m : ℕ}

def Third (c : ℕ) : Prop := c = 1 ∨ c = 2
def mark (d c : ℕ) : Point d := fun _ => (c : ℝ)/3
def digit (c k : ℕ) : ℕ := c*2^k / 3
def residue (c k : ℕ) : ℕ := c*2^k % 3

theorem third_residue (hc : Third c) (k : ℕ) : Third (residue c k) := by
  unfold Third at hc
  unfold Third residue
  induction k with
  | zero => simp only [pow_zero,mul_one]; omega
  | succ k ih => rw [pow_succ,← mul_assoc]; omega

theorem digit_identity (c k : ℕ) : c * 2^k = 3 * digit c k + residue c k :=
  (Nat.div_add_mod _ _).symm

theorem digit_comp (c m a : ℕ) :
    digit c (m+a) = digit c m * 2^a + digit (residue c m) a := by
  have h₁ := digit_identity c (m+a)
  have h₂ : c * 2^(m+a) = 3 * (digit c m * 2^a) + residue c m * 2^a := by
    rw [pow_add,← mul_assoc,digit_identity c m]
    ring
  have h₃ := digit_identity (residue c m) a
  have h₄ : residue c (m+a) < 3 := Nat.mod_lt _ (by decide)
  have h₅ : residue (residue c m) a < 3 := Nat.mod_lt _ (by decide)
  omega

theorem digit_lt (hc : Third c) (k : ℕ) : digit c k < 2^k := by
  have hn := count_pos k
  unfold digit
  rcases hc with rfl | rfl <;> omega

def active (d : ℕ) (hc : Third c) (k : ℕ) : Addr d k :=
  fun _ => ⟨digit c k,digit_lt hc k⟩

theorem relative_mark (d : ℕ) (hc : Third c) (k : ℕ) :
    localGridCoordinates (active d hc k) (mark d c) = mark d (residue c k) := by
  funext i
  change scale k * ((c : ℝ)/3) - (digit c k : ℝ) = (residue c k : ℝ)/3
  have h : (c : ℝ)*scale k = 3 * (digit c k : ℝ) + (residue c k : ℝ) := by
    unfold scale
    exact_mod_cast digit_identity c k
  linarith only [h]

theorem one_third_buffer (d : ℕ) (hc : Third c) (k : ℕ) (i : Fin d) :
    (1:ℝ)/3 ≤ localGridCoordinates (active d hc k) (mark d c) i ∧
      localGridCoordinates (active d hc k) (mark d c) i ≤ (2:ℝ)/3 := by
  rw [relative_mark]
  rcases third_residue hc k with h | h <;> simp [mark,h] <;> norm_num

theorem mark_inside (d : ℕ) (hc : Third c) (k : ℕ) :
    mark d c ∈ inner (active d hc k) := by
  intro i
  have hh := one_third_buffer d hc k i
  change (1:ℝ)/3 ≤ scale k * mark d c i - (active d hc k i : ℝ) ∧
    scale k * mark d c i - (active d hc k i : ℝ) ≤ (2:ℝ)/3 at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem unique_active (hc : Third c) {v : Addr d k} (hx : mark d c ∈ box v) :
    v = active d hc k := (same_level_unique (mark_inside d hc k) hx).symm

def chart (v : Addr d k) : Point d →ᵃ[ℝ] Point d :=
  homothetyAffine (gridOrigin v) (scale k)⁻¹

theorem chart_scaled (v : Addr d k) (x : Point d) (i : Fin d) :
    scale k * chart v x i = (v i : ℝ) + x i := by
  have h := congrFun (localGridCoordinates_homothety _ (count_pos k) v x) i
  change scale k * chart v x i - (v i : ℝ) = x i at h
  linarith only [h]

theorem chart_image (v : Addr d k) : chart v '' unitCube d = box v := by
  ext x
  rw [mem_box]
  constructor
  · rintro ⟨y,hy,rfl⟩
    change localGridCoordinates v
      (homothetyAffine (gridOrigin v) ((2^k : ℕ) : ℝ)⁻¹ y) ∈ unitCube d
    rw [localGridCoordinates_homothety _ (count_pos k)]
    exact hy
  · exact fun h => ⟨_,h,grid_reconstruction_at_base _ (count_pos k) v x⟩

theorem chart_cell (v : Addr d k) (σ : Order d) :
    chart v '' orderedUnitSimplex σ = cell v σ := by
  ext x
  rw [mem_cell]
  constructor
  · rintro ⟨y,hy,rfl⟩
    change localGridCoordinates v
      (homothetyAffine (gridOrigin v) ((2^k : ℕ) : ℝ)⁻¹ y) ∈ orderedUnitSimplex σ
    rw [localGridCoordinates_homothety _ (count_pos k)]
    exact hy
  · exact fun h => ⟨_,h,grid_reconstruction_at_base _ (count_pos k) v x⟩

/-- No resetting of the marked point in the previous active frame. -/
theorem active_comp (d : ℕ) (hc : Third c) (m a : ℕ) (x : Point d) :
    chart (active d hc m) (chart (active d (third_residue hc m) a) x) =
      chart (active d hc (m+a)) x := by
  funext i
  apply mul_left_cancel₀ (scale_pos (m+a)).ne'
  rw [chart_scaled (active d hc (m+a))]
  have hs : scale (m+a) = scale a * scale m := by simp [scale,pow_add,mul_comm]
  rw [hs,mul_assoc,chart_scaled,mul_add,chart_scaled]
  have hd : (digit c (m+a) : ℝ) =
      (digit c m : ℝ) * scale a + (digit (residue c m) a : ℝ) := by
    unfold scale
    exact_mod_cast digit_comp c m a
  change scale a * (digit c m : ℝ) + ((digit (residue c m) a : ℝ) + x i) =
    (digit c (m+a) : ℝ) + x i
  linarith only [hd]

theorem active_nested (d : ℕ) (hc : Third c) (m a : ℕ) :
    box (active d hc (m+a)) ⊆ box (active d hc m) := by
  rw [← chart_image,← chart_image]
  rintro _ ⟨x,hx,rfl⟩
  rw [← active_comp]
  refine ⟨_,box_subset (active d (third_residue hc m) a) ?_,rfl⟩
  rw [← chart_image]
  exact ⟨x,hx,rfl⟩

def other (n : ℕ) := if n % 2 = 0 then n+1 else n-1

theorem other_spec (n : ℕ) :
    (other n + 1 = n ∨ n + 1 = other n) ∧ other n / 2 = n / 2 := by
  unfold other
  split <;> omega

theorem digit_margin (hc : Third c) (ha : 24 ≤ 2^a) :
    7 ≤ digit c a ∧ digit c a + 1 + 7 ≤ 2^a := by
  unfold digit
  rcases hc with rfl | rfl <;> omega

def host (j : Fin d) (hc : Third c) (ha : 24 ≤ 2^a) : Addr d a :=
  fun i => if i = j then
    ⟨other (digit c a), by
      have hm := digit_margin hc ha
      have hh := (other_spec (digit c a)).1
      omega⟩
    else active d hc a i

theorem active_deep (d : ℕ) (hc : Third c) (ha : 24 ≤ 2^a) :
    Deep (active d hc a) 6 := by
  intro i
  have h := digit_margin hc ha
  change 6 ≤ digit c a ∧ digit c a + 1 + 6 ≤ 2^a
  omega

theorem host_deep (j : Fin d) (hc : Third c) (ha : 24 ≤ 2^a) : Deep (host j hc ha) 6 := by
  intro i
  by_cases he : i = j
  · have hm := digit_margin hc ha
    have hh := (other_spec (digit c a)).1
    simp only [host,if_pos he]
    omega
  · simp only [host,if_neg he]
    exact active_deep d hc ha i

theorem sibling (j : Fin d) (hc : Third c) (ha : 24 ≤ 2^a) :
    (∀ i, (host j hc ha i).val / 2 = (active d hc a i).val / 2) ∧
    (∀ i, i ≠ j → host j hc ha i = active d hc a i) ∧
    ((host j hc ha j).val + 1 = (active d hc a j).val ∨
      (active d hc a j).val + 1 = (host j hc ha j).val) := by
  refine ⟨?_,fun i h => by simp [host,h],?_⟩
  · intro i
    by_cases he : i = j
    · simpa [host,he,active] using (other_spec (digit c a)).2
    · simp [host,he]
  · simpa [host,active] using (other_spec (digit c a)).1

/-- Every coarse neighbor, including a vertex neighbor, is itself a
complete standard block. Any incident leaf has that same coarse level. -/
theorem buffer {K : Mesh d} (hK : TransitionMesh a b K) {v w : Addr d a}
    (hab : a ≤ b) (hv : Deep v 6) (hw : (box v ∩ box w).Nonempty) :
    Leaf a b w ∧ restrictComplex K (box w) = restrictComplex (standard d a) (box w) ∧
      ∀ l (u : Addr d l), Leaf a b u → (box w ∩ box u).Nonempty → l = a := by
  obtain ⟨x,hx,hy⟩ := hw
  have hc : StrictClear a (↑(3:ℕ) : ℝ) x := (hv.clear hx).weaken (by norm_num)
  have hd : Deep w 3 := hc.deep hy
  refine ⟨⟨le_rfl,hab,Or.inr (hd.mono (by decide)),Or.inl rfl⟩,hK.block _ hd,?_⟩
  rintro l u hu ⟨y,h₁,h₂⟩
  exact protected_level hd h₁ hu h₂

theorem host_ne (j : Fin d) (hc : Third c) (ha : 24 ≤ 2^a) :
    host j hc ha ≠ active d hc a := by
  intro he
  have h := (sibling j hc ha).2.2
  rw [he] at h
  omega

theorem host_disjoint (j : Fin d) (hc : Third c) (ha : 24 ≤ 2^a) :
    Disjoint (inner (host j hc ha)) (box (active d hc a)) :=
  disjoint_left.mpr fun _ hx hy => host_ne j hc ha (same_level_unique hx hy)

/-- The blocks really touch, even though the host interior avoids
the entire closed active block. -/
theorem host_touches (j : Fin d) (hc : Third c) (ha : 24 ≤ 2^a) :
    (box (host j hc ha) ∩ box (active d hc a)).Nonempty := by
  let v := active d hc a
  let w := host j hc ha
  let x : Point d := fun i => max (v i : ℝ) (w i : ℝ) / scale a
  have hx (i : Fin d) : scale a * x i = max (v i : ℝ) (w i : ℝ) := by
    unfold x
    field_simp [(scale_pos a).ne'] <;> ring
  have hbound (i : Fin d) : (v i : ℝ) ≤ (w i : ℝ)+1 ∧ (w i : ℝ) ≤ (v i : ℝ)+1 := by
    by_cases he : i = j
    · subst i
      have h : (w j).val + 1 = (v j).val ∨ (v j).val + 1 = (w j).val :=
        (sibling j hc ha).2.2
      have h₁ : (v j).val ≤ (w j).val+1 := by omega
      have h₂ : (w j).val ≤ (v j).val+1 := by omega
      exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
    · have hi : w i = v i := (sibling j hc ha).2.1 i he
      rw [hi]
      constructor <;> linarith
  refine ⟨x,?_,?_⟩
  · intro i
    rw [hx]
    exact ⟨le_max_right _ _,max_le (hbound i).1 (by change (w i : ℝ) ≤ (w i : ℝ)+1; linarith)⟩
  · intro i
    rw [hx]
    exact ⟨le_max_left _ _,max_le (by change (v i : ℝ) ≤ (v i : ℝ)+1; linarith) (hbound i).2⟩

theorem chart_inner {v : Addr d k} (hv : Deep v 1) :
    box v ⊆ {x | ∀ i, 0 < x i ∧ x i < 1} := by
  intro x hx i
  have h := hv.clear hx i
  norm_num at h
  constructor
  · apply (mul_lt_mul_iff_right₀ (scale_pos k)).mp
    rw [mul_zero]
    linarith only [h.1]
  · apply (mul_lt_mul_iff_right₀ (scale_pos k)).mp
    rw [mul_one]
    linarith only [h.2]

theorem chart_enters {v : Addr d k} {x : Point d} (h : ∀ i, 0 < x i ∧ x i < 1) :
    chart v x ∈ inner v := by
  intro i
  rw [chart_scaled]
  constructor <;> linarith only [(h i).1,(h i).2]

end RitzPk.Completion.Geometry.Transition
