import RitzPk.Seeds.PacketAlgebra

noncomputable section
set_option autoImplicit false
namespace RitzPk
open scoped BigOperators Classical

/-- The first component is the highest binary digit. -/
def PacketWord : ℕ → Type
  | 0 => PUnit
  | n+1 => Bool × PacketWord n

instance packetWordFintype : (n : ℕ) → Fintype (PacketWord n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n+1 => by
    change Fintype (Bool × PacketWord n)
    letI := packetWordFintype n
    infer_instance

def packetNode : (n : ℕ) → PacketWord n → ℕ
  | 0, _ => 0
  | n+1, w => (if w.1 then 2^n else 0)+packetNode n w.2

def packetParity : (n : ℕ) → PacketWord n → Bool
  | 0, _ => false
  | n+1, w => if w.1 then !(packetParity n w.2) else packetParity n w.2

def packetOnes : (n : ℕ) → PacketWord n → ℕ
  | 0, _ => 0
  | n+1, w => (if w.1 then 1 else 0)+packetOnes n w.2

def packetSign (n : ℕ) (w : PacketWord n) : ℝ :=
  if packetParity n w then -1 else 1

theorem packetSign_cons (n : ℕ) (b : Bool) (w : PacketWord n) :
    packetSign (n+1) (b,w) = (if b then (-1:ℝ) else 1)*packetSign n w := by
  cases b <;> cases h : packetParity n w <;> simp [packetSign,packetParity,h]

theorem packetSign_eq_pow_ones (n : ℕ) (w : PacketWord n) :
    packetSign n w = (-1:ℝ)^(packetOnes n w) := by
  induction n with
  | zero => simp [packetSign,packetParity,packetOnes]
  | succ n ih =>
    rcases w with ⟨b,w⟩
    rw [packetSign_cons,ih]
    cases b <;> simp [packetOnes,pow_succ,pow_add]

theorem packetNode_lt (n : ℕ) (w : PacketWord n) : packetNode n w < 2^n := by
  induction n with
  | zero => simp [packetNode]
  | succ n ih =>
    rcases w with ⟨b,w⟩
    have hw := ih w
    have hp : 0 < 2^n := by positivity
    cases b <;> simp only [packetNode,Bool.false_eq_true,if_false,if_true,zero_add,pow_succ]
      <;> omega

theorem packetNode_injective (n : ℕ) : Function.Injective (packetNode n) := by
  induction n with
  | zero => intro u v h; exact @Subsingleton.elim PUnit _ u v
  | succ n ih =>
    rintro ⟨b,u⟩ ⟨c,v⟩ h
    have hu := packetNode_lt n u
    have hv := packetNode_lt n v
    cases b <;> cases c <;> simp only [packetNode,Bool.false_eq_true,if_true,if_false,zero_add] at h
    · exact congrArg (fun w => (false,w)) (ih h)
    · omega
    · omega
    · exact congrArg (fun w => (true,w)) (ih (Nat.add_left_cancel h))

/-- Binary decoding is explicit; no cardinality argument hides omitted
or repeated integer nodes. -/
def packetDecode : (n : ℕ) → Fin (2^n) → PacketWord n
  | 0, _ => PUnit.unit
  | n+1, j =>
    if h : j.val < 2^n then (false,packetDecode n ⟨j.val,h⟩)
    else (true,packetDecode n ⟨j.val-2^n,by
      have hj := Nat.lt_of_lt_of_eq j.isLt (pow_succ 2 n)
      omega⟩)

theorem packetNode_decode (n : ℕ) (j : Fin (2^n)) :
    packetNode n (packetDecode n j) = j.val := by
  induction n with
  | zero =>
    have hj : j.val < 1 := by simpa using j.isLt
    simp only [packetNode]
    omega
  | succ n ih =>
    unfold packetDecode
    split_ifs with h
    · simp only [packetNode,Bool.false_eq_true,if_false,zero_add,ih]
    · simp only [packetNode,if_true,ih]
      omega

def packetNodeEquiv (n : ℕ) : PacketWord n ≃ Fin (2^n) where
  toFun w := ⟨packetNode n w,packetNode_lt n w⟩
  invFun := packetDecode n
  left_inv w := packetNode_injective n (packetNode_decode n _)
  right_inv j := Fin.ext (packetNode_decode n j)

theorem packetWord_card (n : ℕ) : Fintype.card (PacketWord n) = 2^n := by
  simpa using Fintype.card_congr (packetNodeEquiv n)

abbrev PacketStage (n : ℕ) (b : Bool) :=
  {w : PacketWord (n+1) // packetParity (n+1) w = b}

/-- Fixing the parity uniquely determines the first bit from the tail.
This gives the two exact stage counts without discarding any atom. -/
def packetStageEquiv (n : ℕ) (b : Bool) : PacketStage n b ≃ PacketWord n where
  toFun w := w.val.2
  invFun w := ⟨(if b then !(packetParity n w) else packetParity n w,w),by
    cases b <;> cases h : packetParity n w <;> simp [packetParity,h]⟩
  left_inv w := by
    rcases w with ⟨⟨a,w⟩,h⟩
    apply Subtype.ext
    cases a <;> cases b <;> cases hp : packetParity n w <;>
      simp [packetParity,hp] at h ⊢
  right_inv _ := rfl

theorem packetStage_card (n : ℕ) (b : Bool) : Fintype.card (PacketStage n b) = 2^n := by
  rw [Fintype.card_congr (packetStageEquiv n b),packetWord_card]

private theorem packet_sum_bool (f : Bool → ℝ) :
    (∑ b, f b) = f false+f true := by
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide]
  simp

/-- The literal sum has the finite-difference orientation (-1)^n. -/
theorem packetSignedSum_eq (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (∑ w : PacketWord n, packetSign n w*f (x+(packetNode n w : ℝ))) =
      (-1:ℝ)^n*binarySignedSum f n x := by
  induction n generalizing x with
  | zero => simp [PacketWord,packetSign,packetParity,packetNode,binarySignedSum]
  | succ n ih =>
    change (∑ w : Bool × PacketWord n,
      packetSign (n+1) w*f (x+(packetNode (n+1) w : ℝ))) = _
    rw [Fintype.sum_prod_type,packet_sum_bool]
    simp only [packetSign_cons,packetNode,Bool.false_eq_true,if_false,if_true,zero_add,
      Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,one_mul,neg_one_mul,neg_mul]
    have hshift : (∑ w : PacketWord n,
        -(packetSign n w*f (x+((2:ℝ)^n+(packetNode n w : ℝ))))) =
        -(∑ w : PacketWord n, packetSign n w*f ((x+(2:ℝ)^n)+(packetNode n w : ℝ))) := by
      rw [Finset.sum_neg_distrib]
      simp only [add_assoc]
    rw [hshift,ih,ih,binarySignedSum,pow_succ]
    ring

def packetStageSum (n : ℕ) (b : Bool) (f : ℕ → ℝ) : ℝ :=
  ∑ w : PacketWord n, if packetParity n w = b then f (packetNode n w) else 0

theorem packetStageSum_difference (n : ℕ) (f : ℕ → ℝ) :
    packetStageSum n false f-packetStageSum n true f =
      ∑ w : PacketWord n, packetSign n w*f (packetNode n w) := by
  unfold packetStageSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w hw
  cases h : packetParity n w <;> simp [packetSign,h]

theorem packet_polynomial_balance (k : ℕ) (p : Polynomial ℝ)
    (hp : p.natDegree ≤ k) (x : ℝ) :
    packetStageSum (k+1) false (fun j => p.eval (x+(j:ℝ))) =
      packetStageSum (k+1) true (fun j => p.eval (x+(j:ℝ))) := by
  apply sub_eq_zero.mp
  rw [packetStageSum_difference,packetSignedSum_eq (fun y => p.eval y) (k + 1) x,
    binary_packet_vanishes_unconditional k p hp x,mul_zero]

/-- Explicit stage counts as real sums, useful for the physical weights.
The parity equivalence above gives the exact cardinality of each stage. -/
theorem packetStageSum_one (n : ℕ) (b : Bool) :
    packetStageSum (n+1) b (fun _ => 1) = (2:ℝ)^n := by
  have hcard := packetStage_card n b
  unfold PacketStage at hcard
  rw [Fintype.card_subtype] at hcard
  simp [packetStageSum, hcard]

theorem packetStageSum_const (n : ℕ) (b : Bool) (c : ℝ) :
    packetStageSum (n+1) b (fun _ => c) = (2:ℝ)^n*c := by
  have he : packetStageSum (n+1) b (fun _ => c) =
      packetStageSum (n+1) b (fun _ => 1)*c := by
    unfold packetStageSum
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro w hw
    split_ifs <;> simp
  rw [he,packetStageSum_one]

end RitzPk
