import RitzPk.CuspNecessity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
set_option autoImplicit false
namespace RitzPk.Cusp
open RitzMain.Analysis.Sobolev Set Metric
open scoped Topology

variable {n d : ℕ}

abbrev X {n : ℕ} : Fin (n+2) := ⟨0,by omega⟩
abbrev Y {n : ℕ} : Fin (n+2) := ⟨1,by omega⟩

@[simp] theorem X_ne_Y : (X : Fin (n+2)) ≠ Y := by simp [X,Y]
@[simp] theorem Y_ne_X : (Y : Fin (n+2)) ≠ X := X_ne_Y.symm

def box (d : ℕ) : Set (E d) := {z | ∀ j, |z j| < 1}

theorem coord_cont (i : Fin d) : Continuous (fun z : E d => z i) :=
  PiLp.continuous_apply 2 _ i

theorem coord_lt {z : E d} {r : ℝ} (hz : z ∈ ball 0 r) (i : Fin d) : |z i| < r := by
  rw [mem_ball,dist_zero_right] at hz
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le z i).trans_lt hz

theorem box_open (d : ℕ) : IsOpen (box d) := by
  rw [box, setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (coord_cont i).abs continuous_const

theorem box_bounded (d : ℕ) : Bornology.IsBounded (box d) := by
  refine (isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt d, ?_⟩
  intro z hz
  rw [mem_closedBall,dist_zero_right]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    _ ≤ ∑ _i : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs,one_pow] using
        (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (hz i).le
    _ = (d:ℝ) := by simp

/-- The open power horn, with its tip at zero. -/
def inward (n : ℕ) (p : ℝ) (hp : 1 < p) : TopologicalSpace.Opens (E (n+2)) :=
  ⟨box (n+2) ∩ {z | 0 < z X ∧ |z Y| < (z X)^p},
   (box_open _).inter ((isOpen_lt continuous_const (coord_cont X)).inter
     (isOpen_lt (coord_cont Y).abs
       ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp (coord_cont X))))⟩

theorem mem_inward {p : ℝ} {hp : 1 < p} {z : E (n+2)} :
    z ∈ inward n p hp ↔ (∀ j, |z j| < 1) ∧ 0 < z X ∧ |z Y| < (z X)^p := Iff.rfl

theorem inward_bounded (n : ℕ) (p : ℝ) (hp : 1 < p) :
    Bornology.IsBounded (inward n p hp : Set (E (n+2))) :=
  (box_bounded _).subset fun _ h => h.1

theorem single_mem_box {t : ℝ} (ht : |t| < 1) (i : Fin d) :
    PiLp.single 2 i t ∈ box d := by
  intro j
  rw [PiLp.single_apply]
  split
  · exact ht
  · simp

theorem zero_frontier_inward (n : ℕ) (p : ℝ) (hp : 1 < p) :
    (0 : E (n+2)) ∈ frontier (inward n p hp : Set _) := by
  rw [(inward n p hp).isOpen.frontier_eq]
  constructor
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨t,ht,h⟩ := exists_between (lt_min hε zero_lt_one)
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp h
    refine ⟨PiLp.single 2 X t, ⟨single_mem_box (by simpa [abs_of_pos ht]) _,?_⟩,?_⟩
    · simpa [PiLp.single_apply] using And.intro ht (Real.rpow_pos_of_pos ht p)
    · simpa [dist_zero_left,PiLp.norm_single,Real.norm_eq_abs,abs_of_pos ht]
  · intro h
    simpa using (mem_inward.mp h).2.1

theorem inward_nonempty (n : ℕ) (p : ℝ) (hp : 1 < p) :
    (inward n p hp : Set (E (n+2))).Nonempty :=
  closure_nonempty_iff.mp ⟨_,frontier_subset_closure (zero_frontier_inward n p hp)⟩

end RitzPk.Cusp
