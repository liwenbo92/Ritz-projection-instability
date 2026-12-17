import RitzPk.Completion.Inputs.CatalogueRetainedRowEnergy
import Mathlib.Data.Nat.Pairing

/-!
# A literal countable catalogue with unbounded retained rows per degree

Degree index s represents k=s+1. Its rows are the two-adic progression
`siblingLevel s (t+shift s)`. A finite shift discards precisely an initial
part of that progression. Every remaining row contains every positive
source depth. Pairing/unpairing enumerates the actual triples and proves
their coverage; the input is never reconstructed after a grading query.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Inputs
open Set Filter
open scoped Classical Topology

def retainedRow (shift : ℕ → ℕ) (s t : ℕ) : ℕ :=
  siblingLevel s (t+shift s)

theorem retainedRow_pair_injective (shift : ℕ → ℕ) :
    Function.Injective (fun p : ℕ × ℕ => retainedRow shift p.1 p.2) := by
  rintro ⟨s,t⟩ ⟨s',t'⟩ h
  have hp : (s,t+shift s) = (s',t'+shift s') := siblingLevel_pair_injective h
  have hs : s=s' := congrArg Prod.fst hp
  subst s'
  have ht : t+shift s=t'+shift s := congrArg Prod.snd hp
  exact Prod.ext rfl (by omega)

theorem retainedRow_ge_index (shift : ℕ → ℕ) (s t : ℕ) :
    t+shift s+1 ≤ retainedRow shift s t := by
  have hp : 1 ≤ 2^(s+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hprod : t+shift s+1 ≤ 2^(s+1)*(t+shift s+1) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (t+shift s+1) hp
  exact hprod.trans (siblingLevel_bounds s (t+shift s)).1

theorem retainedRow_unbounded (shift : ℕ → ℕ) (s M : ℕ) :
    ∃ t, M ≤ retainedRow shift s t :=
  ⟨M, le_trans (by omega) (retainedRow_ge_index shift s M)⟩

theorem retainedRow_strictMono (shift : ℕ → ℕ) (s : ℕ) :
    StrictMono (retainedRow shift s) := by
  intro i j hij
  unfold retainedRow siblingLevel
  exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by norm_num) _)

def catalogueDecode (i : ℕ) : (ℕ × ℕ) × ℕ :=
  (Nat.unpair (Nat.unpair i).1, (Nat.unpair i).2)

def catalogueEncode (s t j : ℕ) : ℕ := Nat.pair (Nat.pair s t) j

@[simp] theorem catalogueDecode_encode (s t j : ℕ) :
    catalogueDecode (catalogueEncode s t j) = ((s,t),j) := by
  simp [catalogueDecode, catalogueEncode]

theorem catalogueEncode_decode (i : ℕ) :
    catalogueEncode (catalogueDecode i).1.1 (catalogueDecode i).1.2
      (catalogueDecode i).2 = i := by
  simp only [catalogueEncode, catalogueDecode, Nat.pair_unpair]

theorem catalogueDecode_injective : Function.Injective catalogueDecode := by
  intro i j hij
  calc
    i = catalogueEncode (catalogueDecode i).1.1 (catalogueDecode i).1.2
        (catalogueDecode i).2 := (catalogueEncode_decode i).symm
    _ = catalogueEncode (catalogueDecode j).1.1 (catalogueDecode j).1.2
        (catalogueDecode j).2 := by rw [hij]
    _ = j := catalogueEncode_decode j

def catalogueDegreeIndex (i : ℕ) : ℕ := (catalogueDecode i).1.1
def catalogueRowCopy (i : ℕ) : ℕ := (catalogueDecode i).1.2
def catalogueDepthIndex (i : ℕ) : ℕ := (catalogueDecode i).2

def retainedAddress (shift : ℕ → ℕ) (i : ℕ) : ℕ × ℕ :=
  (retainedRow shift (catalogueDegreeIndex i) (catalogueRowCopy i), catalogueDepthIndex i)

def retainedLevel (shift : ℕ → ℕ) (i : ℕ) : ℕ :=
  siblingLevel (retainedAddress shift i).1 (retainedAddress shift i).2

theorem retainedAddress_injective (shift : ℕ → ℕ) : Function.Injective (retainedAddress shift) := by
  intro i j h
  have hrow : retainedRow shift (catalogueDegreeIndex i) (catalogueRowCopy i)=
      retainedRow shift (catalogueDegreeIndex j) (catalogueRowCopy j) := congrArg Prod.fst h
  have hpair : (catalogueDecode i).1 = (catalogueDecode j).1 := retainedRow_pair_injective shift hrow
  have hdepth := congrArg Prod.snd h
  apply catalogueDecode_injective
  exact Prod.ext hpair hdepth

theorem retainedLevel_injective (shift : ℕ → ℕ) : Function.Injective (retainedLevel shift) :=
  enumeratedSiblingLevel_injective _ (retainedAddress_injective shift)

theorem retainedLevel_positive (shift : ℕ → ℕ) (i : ℕ) : 0 < retainedLevel shift i :=
  siblingLevel_positive _ _

@[simp] theorem retainedAddress_encode (shift : ℕ → ℕ) (s t j : ℕ) :
    retainedAddress shift (catalogueEncode s t j)=(retainedRow shift s t,j) := by
  simp [retainedAddress, catalogueDegreeIndex, catalogueRowCopy, catalogueDepthIndex]

@[simp] theorem retainedLevel_encode (shift : ℕ → ℕ) (s t j : ℕ) :
    retainedLevel shift (catalogueEncode s t j)=siblingLevel (retainedRow shift s t) j := by
  simp [retainedLevel]

@[simp] theorem catalogueDegreeIndex_encode (s t j : ℕ) :
    catalogueDegreeIndex (catalogueEncode s t j)=s := by
  simp [catalogueDegreeIndex]

@[simp] theorem catalogueDepthIndex_encode (s t j : ℕ) :
    catalogueDepthIndex (catalogueEncode s t j)=j := by
  simp [catalogueDepthIndex]

/-- The shift is selected once from each degree's own numerical bank
constants. It is independent of later mesh grading and source tails. -/
def energyRowShift (E B : ℕ → ℝ) (hB : ∀ s, 0 ≤ B s)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (s : ℕ) : ℕ :=
  Nat.find (rowEnergyThreshold_exists (E s) (B s) ε₀ (hB s) hε₀)

theorem energyRowShift_admissible (E B : ℕ → ℝ) (hB : ∀ s, 0 ≤ B s)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (s t : ℕ) :
    RowEnergyAdmissible (E s) (B s) ε₀
      (retainedRow (energyRowShift E B hB ε₀ hε₀) s t) := by
  apply Nat.find_spec (rowEnergyThreshold_exists (E s) (B s) ε₀ (hB s) hε₀)
  exact le_trans (by unfold energyRowShift; omega)
    (retainedRow_ge_index (energyRowShift E B hB ε₀ hε₀) s t)

/-- Any later row lower bound can be met for the requested degree
inside the catalogue already used to define the common input. -/
theorem energyRetainedRows_cofinal (E B : ℕ → ℝ) (hB : ∀ s, 0 ≤ B s)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (s M : ℕ) :
    ∃ t, M ≤ retainedRow (energyRowShift E B hB ε₀ hε₀) s t ∧
      RowEnergyAdmissible (E s) (B s) ε₀
        (retainedRow (energyRowShift E B hB ε₀ hε₀) s t) := by
  obtain ⟨t, ht⟩ := retainedRow_unbounded (energyRowShift E B hB ε₀ hε₀) s M
  exact ⟨t, ht, energyRowShift_admissible E B hB ε₀ hε₀ s t⟩

end RitzPk.Completion.Inputs
