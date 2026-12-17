import RitzPk.Seeds.TangentialPackets

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators

def rootNetwork (i : Fin 2) : Fin 3 := if i.val = 0 then 0 else 2

def childNetwork (stage : Bool) (i : Fin 2) : Fin 3 :=
  if stage then (if i.val = 0 then 1 else 2) else (if i.val = 0 then 0 else 1)

structure PacketParameters (d k : ℕ) where
  dimension : 3 ≤ d
  degree : 1 ≤ k
  M : ℕ
  positive : 0 < M
  divisible : 2^(k+1) ∣ M
  large : 100^(d+2) < M
  eight_lt : 8 < M

namespace PacketParameters
variable {d k : ℕ} (p : PacketParameters d k)

def ratio : ℝ := (p.M : ℝ)⁻¹

def childCount : ℕ := 3*p.M^(d-2)

def tangentialIndex (i : Fin (d-1)) : Fin d :=
  ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le d 1)⟩

def normalIndex : Fin d := ⟨d-1, by have := p.dimension; omega⟩

def normalCoordinate (x : E d) : ℝ := x p.normalIndex

/-- Keep the packet argument explicit: the coordinate formula itself does
not mention it, so a section variable would be omitted from the API. -/
def tangentialProjection (_p : PacketParameters d k) (x : E d) : E (d-1) :=
  WithLp.toLp 2 (fun i => x (tangentialIndex i))

def halfWidth (i : Fin (d-1)) : ℝ :=
  4*((p.M : ℝ)/100)^((d-1)-1-i.val)

def closedBox : Set (E (d-1)) :=
  {z | ∀ i, |z i| ≤ p.halfWidth i}

def notch : Set (E d) :=
  {x | 0 ≤ p.normalCoordinate x ∧ p.normalCoordinate x ≤ 1 ∧
    ∀ i : Fin (d-1),
      if i.val+1 = d-1 then
        2 ≤ x (tangentialIndex i) ∧ x (tangentialIndex i) ≤ 4
      else |x (tangentialIndex i)| ≤ 2}

def parentSet : Set (E d) :=
  {x | (∀ i : Fin (d-1), |x (tangentialIndex i)| < p.halfWidth i) ∧
    |p.normalCoordinate x| < 2} \ p.notch

def ridge (s : ℝ) : ℝ := if s ≤ -1/2 then 1 else if s ≤ 1/2 then 1/2-s else 0

def portCenter (i : Fin 2) : ℝ := if i.val = 0 then 1 else -1

def port (i : Fin 2) : Set (E d) :=
  {x | p.normalCoordinate x = 0 ∧ ∀ j : Fin (d-1),
    if j.val = 0 then |x (tangentialIndex j)-portCenter i| ≤ 1/8
    else if j.val+1 = d-1 then
      3 ≤ x (tangentialIndex j) ∧ x (tangentialIndex j) ≤ 4
    else |x (tangentialIndex j)| ≤ 1/8}

/-- Signed cyclic permutation on tangential variables, fixing the normal.
It is the same orthogonal map for every child. -/
def rotationFormula (x : E d) : E d := WithLp.toLp 2 (fun i =>
  if i.val = d-1 then x i
  else if i.val = 0 then x ⟨d-2, by have := p.dimension; omega⟩
  else if i.val = 1 then -x ⟨0, by have := p.dimension; omega⟩
  else x ⟨i.val-1, by have := i.isLt; omega⟩)

def childCenter (j : Fin p.childCount) : E d := WithLp.toLp 2 (fun i =>
  if i.val = 0 then 40*p.ratio*((j.val : ℝ)-((p.childCount : ℝ)-1)/2) else 0)

def stage (j : Fin p.childCount) : Bool :=
  packetParity (k+1)
    (packetDecode (k+1) ⟨j.val % 2^(k+1), Nat.mod_lt _ (pow_pos (by decide) _)⟩)

theorem ratio_pos : 0 < p.ratio := inv_pos.mpr (by exact_mod_cast p.positive)

theorem childCount_pos : 0 < p.childCount := by
  unfold childCount
  exact Nat.mul_pos (by decide) (pow_pos p.positive _)

theorem totalWeight :
    (p.childCount : ℝ)*p.ratio^(d-2) = 3 := by
  simpa only [childCount, ratio, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
    packet_total_weight d p.M (by have := p.dimension; omega) p.positive

theorem halfWidth_pos (i : Fin (d-1)) : 0 < p.halfWidth i := by
  unfold halfWidth
  have hM : 0 < (p.M : ℝ) := by exact_mod_cast p.positive
  positivity

end PacketParameters

/-- The scale is a large divisible integer, not a limit taken after the
parent shape has been frozen. -/
theorem packetParameters_exists (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k) :
    Nonempty (PacketParameters d k) := by
  let q : ℕ := 2^(k+1)
  let B : ℕ := 100^(d+2)+100
  have hq : 0 < q := pow_pos (by decide) _
  have hmul : B+1 ≤ q*(B+1) := by
    have h := Nat.mul_le_mul_right (B+1) (Nat.succ_le_of_lt hq)
    simpa using h
  refine ⟨{ dimension := hd, degree := hk, M := q*(B+1),
            positive := Nat.mul_pos hq (Nat.succ_pos _), divisible := ?_, large := ?_, eight_lt := ?_ }⟩
  · exact dvd_mul_right q (B+1)
  · have hB : 100^(d+2) < B+1 := by dsimp [B]; omega
    exact lt_of_lt_of_le hB hmul
  · have hB : 8 < B+1 := by dsimp [B]; have := Nat.zero_le (100^(d+2)); omega
    exact lt_of_lt_of_le hB hmul

end RitzPk.Completion.HighDim
