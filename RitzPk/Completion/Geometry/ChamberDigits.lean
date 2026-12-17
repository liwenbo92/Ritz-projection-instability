import RitzPk.Completion.Geometry.ChamberConstruction

/-!
# A compatible sequence of addresses in the ordered simplex

Each position has a phase in `0,...,d`. In phase `r` the first `r`
coordinates have bit one and all others have bit zero. Every block of
length `d+1` visits every phase, for any starting position. Four more
bits give the required margins even for a block starting mid-period.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Chamber.Digits

def digit (d t : ℕ) (i : Fin d) : ℕ := if i.val < t % (d+1) then 1 else 0

def code (d m : ℕ) : ℕ → Fin d → ℕ
  | 0, _ => 0
  | a+1, i => 2 * code d m a i + digit d (m+a) i

@[simp] theorem code_zero (d m : ℕ) (i : Fin d) : code d m 0 i = 0 := rfl

theorem code_succ (d m a : ℕ) (i : Fin d) :
    code d m (a+1) i = 2 * code d m a i + digit d (m+a) i := rfl

theorem code_add (d m a b : ℕ) (i : Fin d) :
    code d m (a+b) i = 2^b * code d m a i + code d (m+a) b i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ,code_succ d m (a+b),ih,code_succ d (m+a),pow_succ,
      Nat.add_assoc m a b]
    ring

theorem visit (d m r : ℕ) (hr : r < d+1) :
    ∃ t < d+1, (m+t) % (d+1) = r := by
  have hu := Nat.mod_lt m (show 0 < d+1 by omega)
  by_cases h : m % (d+1) ≤ r
  · let t := r - m % (d+1)
    have ht : t < d+1 := by dsimp [t]; omega
    have he : m % (d+1) + t = r := by dsimp [t]; omega
    refine ⟨t,ht,?_⟩
    rw [Nat.add_mod,Nat.mod_eq_of_lt ht,he,Nat.mod_eq_of_lt hr]
  · let t := r + (d+1) - m % (d+1)
    have ht : t < d+1 := by dsimp [t]; omega
    have he : m % (d+1) + t = r + (d+1) := by dsimp [t]; omega
    refine ⟨t,ht,?_⟩
    rw [Nat.add_mod,Nat.mod_eq_of_lt ht,he,Nat.add_mod_right,Nat.mod_eq_of_lt hr]

theorem digit_le (d t : ℕ) (i : Fin d) : digit d t i ≤ 1 := by
  unfold digit
  split <;> omega

theorem digit_antitone (d t : ℕ) {i j : Fin d} (hij : i < j) :
    digit d t j ≤ digit d t i := by
  unfold digit
  split_ifs <;> omega

theorem code_lt (d m a : ℕ) (i : Fin d) : code d m a i < 2^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [code_succ,pow_succ]
    have := digit_le d (m+a) i
    omega

theorem code_antitone (d m a : ℕ) {i j : Fin d} (hij : i < j) :
    code d m a j ≤ code d m a i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [code_succ,code_succ]
    have := digit_antitone d (m+a) hij
    omega

theorem positive_of_one (d m a : ℕ) (i : Fin d)
    (h : ∃ t < a, digit d (m+t) i = 1) : 0 < code d m a i := by
  induction a with
  | zero => obtain ⟨t,ht,_⟩ := h; omega
  | succ a ih =>
    obtain ⟨t,ht,he⟩ := h
    rw [code_succ]
    by_cases hta : t < a
    · have := ih ⟨t,hta,he⟩
      omega
    · have : t = a := by omega
      subst t
      omega

theorem upper_of_zero (d m a : ℕ) (i : Fin d)
    (h : ∃ t < a, digit d (m+t) i = 0) : code d m a i + 2 ≤ 2^a := by
  induction a with
  | zero => obtain ⟨t,ht,_⟩ := h; omega
  | succ a ih =>
    obtain ⟨t,ht,he⟩ := h
    rw [code_succ,pow_succ]
    by_cases hta : t < a
    · have h1 := ih ⟨t,hta,he⟩
      have h2 := digit_le d (m+a) i
      omega
    · have : t = a := by omega
      subst t
      have h1 := code_lt d m a i
      omega

theorem strict_of_bit (d m a : ℕ) {i j : Fin d} (hij : i < j)
    (h : ∃ t < a, digit d (m+t) j < digit d (m+t) i) :
    code d m a j < code d m a i := by
  induction a with
  | zero => obtain ⟨t,ht,_⟩ := h; omega
  | succ a ih =>
    obtain ⟨t,ht,he⟩ := h
    rw [code_succ,code_succ]
    by_cases hta : t < a
    · have h1 := ih ⟨t,hta,he⟩
      have h2 := digit_antitone d (m+a) hij
      omega
    · have : t = a := by omega
      subst t
      have h1 := code_antitone d m a hij
      omega

/-- The extra unit at the upper end accounts for appending a one. -/
def Margin (d m a c : ℕ) : Prop :=
  (∀ i, c ≤ code d m a i ∧ code d m a i + c + 1 ≤ 2^a) ∧
  ∀ i j : Fin d, i < j → code d m a j + c ≤ code d m a i

theorem one_period (d m : ℕ) : Margin d m (d+1) 1 := by
  constructor
  · intro i
    constructor
    · obtain ⟨t,ht,hr⟩ := visit d m d (by omega)
      exact positive_of_one d m (d+1) i ⟨t,ht,by simp [digit,hr,i.isLt]⟩
    · obtain ⟨t,ht,hr⟩ := visit d m 0 (by omega)
      exact upper_of_zero d m (d+1) i ⟨t,ht,by simp [digit,hr]⟩
  · intro i j hij
    obtain ⟨t,ht,hr⟩ := visit d m j.val (by omega)
    apply strict_of_bit d m (d+1) hij
    exact ⟨t,ht,by simp [digit,hr,show i.val < j.val from hij]⟩

theorem Margin.grow {d m a c e : ℕ} (h : Margin d m a c) (he : e ≤ 2*c) :
    Margin d m (a+1) e := by
  constructor
  · intro i
    obtain ⟨hl,hu⟩ := h.1 i
    have hd := digit_le d (m+a) i
    rw [code_succ,pow_succ]
    constructor <;> omega
  · intro i j hij
    have h1 := h.2 i j hij
    have h2 := digit_antitone d (m+a) hij
    rw [code_succ,code_succ]
    omega

theorem margins (d m a : ℕ) (ha : d+5 ≤ a) :
    (∀ i, 16 ≤ code d m a i ∧ code d m a i + 16 ≤ 2^a) ∧
    ∀ i j : Fin d, i < j → code d m a j + 16 ≤ code d m a i := by
  have h : Margin d m a 16 := by
    induction a, ha using Nat.le_induction with
    | base =>
      have h2 := (one_period d m).grow (show 2 ≤ 2*1 by decide)
      have h4 := h2.grow (show 4 ≤ 2*2 by decide)
      have h8 := h4.grow (show 8 ≤ 2*4 by decide)
      exact h8.grow (show 16 ≤ 2*8 by decide)
    | succ a _ ih => exact ih.grow (by decide)
  refine ⟨?_,h.2⟩
  intro i
  obtain ⟨hl,hu⟩ := h.1 i
  exact ⟨hl,by omega⟩

end RitzPk.Completion.Geometry.Chamber.Digits
