import RitzPk.Completion.Public.PersistentHistoryData
import RitzMain.Realization.ScaleSelection

/-! Adjacent subdivisions determine all parent maps. A local size
potential is measured in boundary units. Multiplying shape constants
at each return would invalidate an arbitrarily long history. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set MeasureTheory
open scoped Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {k : ℕ}

abbrev Between (k : ℕ) (U V : MappedMesh Ω) :=
  MappedSubdivision (fun _ : Fin U.n => k) U.T (fun _ : Fin V.n => k) V.T

def diagonal (k : ℕ) (U : MappedMesh Ω) : Between k U U where
  parent := id
  reference _ := AffineMap.id ℝ (E d)
  subset _ := Set.Subset.rfl
  coordinate _ _ _ := rfl
  degree _ := le_rfl

/-- Parent uniqueness uses positive volume of each actual fine cell.
No uniqueness of the affine maps outside the images is needed. -/
theorem parent_unique {U V : MappedMesh Ω} (P Q : Between k U V) (t : Fin V.n) :
    P.parent t = Q.parent t := by
  by_contra hne
  have hnull : volume ((U.T (P.parent t)).cell ∩ (U.T (Q.parent t)).cell) = 0 :=
    U.aeDisjoint hne
  exact (Measure.measure_pos_of_nonempty_interior volume (V.interiorsNonempty t)).ne'
    (measure_mono_null (Set.subset_inter (P.subset t) (Q.subset t)) hnull)

structure Adjacent (k : ℕ) (U : ℕ → MappedMesh Ω) where
  step : ∀ j, Between k (U j) (U (j+1))

variable {U : ℕ → MappedMesh Ω}
namespace Adjacent
variable (L : Adjacent k U)

include L in
theorem exists_between (i j : ℕ) (hij : i ≤ j) : Nonempty (Between k (U i) (U j)) := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨diagonal k (U i)⟩
  | succ j _ ih =>
    obtain ⟨S⟩ := ih
    exact ⟨S.trans (L.step j)⟩

def between (i j : ℕ) (hij : i ≤ j) : Between k (U i) (U j) :=
  Classical.choice (L.exists_between i j hij)

theorem self (j : ℕ) (t : Fin (U j).n) :
    (L.between j j le_rfl).parent t = t :=
  parent_unique (L.between j j le_rfl) (diagonal k (U j)) t

theorem comp (i j l : ℕ) (hij : i ≤ j) (hjl : j ≤ l) (t : Fin (U l).n) :
    (L.between i l (hij.trans hjl)).parent t =
      (L.between i j hij).parent ((L.between j l hjl).parent t) :=
  parent_unique (L.between i l (hij.trans hjl)) ((L.between i j hij).trans (L.between j l hjl)) t

theorem follow (i j : ℕ) (h : i ≤ j) (t : Fin (U (j+1)).n) :
    (L.between i (j+1) (h.trans (Nat.le_succ j))).parent t =
      (L.between i j h).parent ((L.step j).parent t) :=
  parent_unique (L.between i (j+1) (h.trans (Nat.le_succ j))) ((L.between i j h).trans (L.step j)) t

end Adjacent

/-- New material includes the wrapper. The exterior and refined cells
of older insertions obey one step of the normalized size inequality. -/
structure Ledger (L : Adjacent k U) (r : ℕ → ℕ) (a : ℝ) where
  fresh : ∀ j, Set (Fin (U j).n)
  initial : ∀ t, t ∈ fresh 0
  size : ∀ j, Fin (U j).n → ℝ
  lower : ∀ j t, a * Metric.diam ((U j).T t).cell ≤ dyadic (r j) * size j t
  upper : ∀ j t, dyadic (r j) * size j t ≤ Metric.diam ((U j).T t).cell
  inherited : ∀ j t, t ∉ fresh (j+1) →
    size j ((L.step j).parent t) ≤ size (j+1) t

namespace Ledger
variable {L : Adjacent k U} {r : ℕ → ℕ} {a : ℝ}
  (V : Ledger L r a)

/-- Last insertion on the actual parent chain. -/
def Origin (j : ℕ) (t : Fin (U j).n) (i : Fin (j+1)) : Prop :=
  (L.between i.val j (Nat.le_of_lt_succ i.isLt)).parent t ∈ V.fresh i.val ∧
  (∀ l (hl : l ≤ j), i.val < l → (L.between l j hl).parent t ∉ V.fresh l) ∧
  V.size i.val ((L.between i.val j (Nat.le_of_lt_succ i.isLt)).parent t) ≤ V.size j t

theorem current (j : ℕ) (t : Fin (U j).n) (ht : t ∈ V.fresh j) :
    V.Origin j t ⟨j, Nat.lt_succ_self j⟩ := by
  simp only [Origin, L.self]
  exact ⟨ht, fun _ hl h => (not_lt_of_ge hl h).elim, le_rfl⟩

theorem origin_exists (j : ℕ) (t : Fin (U j).n) : ∃ i, V.Origin j t i := by
  induction j with
  | zero => exact ⟨_, V.current 0 t (V.initial t)⟩
  | succ j ih =>
    by_cases ht : t ∈ V.fresh (j+1)
    · exact ⟨_, V.current (j+1) t ht⟩
    obtain ⟨i, hborn, hlast, hsize⟩ := ih ((L.step j).parent t)
    have hi := Nat.le_of_lt_succ i.isLt
    refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ?_, ?_, ?_⟩
    · change (L.between i.val (j+1) (hi.trans (Nat.le_succ j))).parent t ∈ V.fresh i.val
      rw [L.follow i.val j hi]
      exact hborn
    · intro l hl hil
      rcases eq_or_lt_of_le hl with h | h
      · subst l
        rw [L.self]
        exact ht
      · have hj := Nat.le_of_lt_succ h
        rw [L.follow l j hj]
        exact hlast _ hj hil
    · change V.size i.val ((L.between i.val (j+1) (hi.trans (Nat.le_succ j))).parent t) ≤ _
      rw [L.follow i.val j hi]
      exact hsize.trans (V.inherited j t ht)

def origin (j : ℕ) (t : Fin (U j).n) : Fin (j+1) := (V.origin_exists j t).choose

def ancestor (j : ℕ) (t : Fin (U j).n) : Fin (U (V.origin j t).val).n :=
  (L.between (V.origin j t).val j (Nat.le_of_lt_succ (V.origin j t).isLt)).parent t

theorem spec (j : ℕ) (t : Fin (U j).n) : V.Origin j t (V.origin j t) :=
  (V.origin_exists j t).choose_spec

theorem origin_fresh (j : ℕ) (t : Fin (U j).n) (ht : t ∈ V.fresh j) :
    (V.origin j t).val = j := by
  refine le_antisymm (Nat.le_of_lt_succ (V.origin j t).isLt) (le_of_not_gt ?_)
  intro h
  exact (V.spec j t).2.1 j le_rfl h (by rw [L.self]; exact ht)

theorem descendant (j : ℕ) (t : Fin (U j).n) :
    a * (dyadic (r j) / dyadic (r (V.origin j t).val)) *
      Metric.diam ((U (V.origin j t).val).T (V.ancestor j t)).cell ≤
      Metric.diam ((U j).T t).cell := by
  let i := (V.origin j t).val
  let p := V.ancestor j t
  have hi := dyadic_pos (r i)
  have hj := dyadic_pos (r j)
  have hn : V.size i p ≤ V.size j t := (V.spec j t).2.2
  calc
    _ = (dyadic (r j) / dyadic (r i)) * (a * Metric.diam ((U i).T p).cell) := by
      dsimp [i, p]
      ring
    _ ≤ (dyadic (r j) / dyadic (r i)) * (dyadic (r i) * V.size i p) :=
      mul_le_mul_of_nonneg_left (V.lower i p) (div_pos hj hi).le
    _ = dyadic (r j) * V.size i p := by field_simp [hi.ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_left hn hj.le).trans (V.upper j t)

end Ledger
end RitzPk.Completion.Public.PolynomialHistory
