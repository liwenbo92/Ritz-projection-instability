import RitzPk.Completion.Geometry.ConnectedClearanceHierarchy
noncomputable section
set_option autoImplicit false
namespace RitzPk.PassageV09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Geometry Set Metric Filter
open scoped Topology BigOperators RealInnerProductSpace
variable {d n m : ℕ}
abbrev Plane (d : ℕ) := E (d+2)

def x (n : ℕ) := dyadic (n+2)
def r (n : ℕ) := x n ^ 3

theorem bounds (n : ℕ) : 0 < x n ∧ x n ≤ 1/4 ∧ 0 < r n ∧ r n ≤ x n / 16 := by
  have hp : 0 < x n := dyadic_pos _
  have hu : x n ≤ 1/4 := (dyadic_le_of_le (show 2 ≤ n+2 by omega)).trans (by norm_num [dyadic])
  unfold r
  exact ⟨hp,hu,by positivity,by nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hu 2) hp.le]⟩

theorem apart (hm : m < n) : x n + r n < x m - r m := by
  have h : x n ≤ x m / 2 := by
    have he : x m / 2 = dyadic (m+2+1) := by simp [x,dyadic,pow_succ]; ring
    rw [he]
    exact dyadic_le_of_le (by omega)
  linarith [(bounds m).1,(bounds m).2.2.2,(bounds n).2.2.2]

def point (d : ℕ) (a b : ℝ) : Plane d :=
  WithLp.toLp 2 (fun i => if i = 0 then a else if i = 1 then b else 1/2)

@[simp] theorem first (d : ℕ) (a b : ℝ) : point d a b 0 = a := by simp [point]
@[simp] theorem second (d : ℕ) (a b : ℝ) : point d a b 1 = b := by simp [point]

def box (d : ℕ) (a b c e : ℝ) := {p : Plane d |
    p 0 ∈ Ioo a b ∧ p 1 ∈ Ioo c e ∧ ∀ i, i ≠ 0 → i ≠ 1 → p i ∈ Ioo (0:ℝ) 1}

theorem mem_point {a b c e u v : ℝ} (hu : u ∈ Ioo a b) (hv : v ∈ Ioo c e) :
    point d u v ∈ box d a b c e := by
  refine ⟨by rwa [first],by rwa [second],?_⟩
  intro i h h'
  norm_num [point,h,h']

theorem box_open (a b c e : ℝ) : IsOpen (box d a b c e) := by
  have hi (i : Fin (d+2)) : Continuous fun p : Plane d => p i := by fun_prop
  have h (i : Fin (d+2)) : IsOpen {p : Plane d | i ≠ 0 → i ≠ 1 → p i ∈ Ioo (0:ℝ) 1} := by
    by_cases h0 : i = 0
    · simp [h0]
    by_cases h1 : i = 1
    · simp [h1]
    simp only [h0,h1,ne_eq,not_false_eq_true,true_implies]
    exact isOpen_Ioo.preimage (hi i)
  refine (isOpen_Ioo.preimage (hi 0)).inter ((isOpen_Ioo.preimage (hi 1)).inter ?_)
  rw [show (fun p : Plane d => ∀ i, i ≠ 0 → i ≠ 1 → p i ∈ Ioo (0:ℝ) 1) =
      ⋂ i, {p : Plane d | i ≠ 0 → i ≠ 1 → p i ∈ Ioo (0:ℝ) 1} by funext p; exact propext (show (∀ i, i ≠ 0 → i ≠ 1 → p i ∈ Ioo (0:ℝ) 1) ↔ p ∈ ⋂ i, {p : Plane d | i ≠ 0 → i ≠ 1 → p i ∈ Ioo (0:ℝ) 1} by simp)]
  exact isOpen_iInter_of_finite h

theorem box_pre (a b c e : ℝ) : IsPreconnected (box d a b c e) := by
  apply Convex.isPreconnected
  intro p hp q hq u v hu hv huv
  exact ⟨convex_Ioo _ _ hp.1 hq.1 hu hv huv,convex_Ioo _ _ hp.2.1 hq.2.1 hu hv huv,
    fun i h h' => convex_Ioo _ _ (hp.2.2 i h h') (hq.2.2 i h h') hu hv huv⟩

def base (d : ℕ) := box d 0 1 (-1) 0
def neck (d n : ℕ) := box d (x n-r n^2) (x n+r n^2) (-(r n^2)) (3*r n)
def room (d n : ℕ) := box d (x n-r n) (x n+r n) (2*r n) (4*r n)
def domain (d : ℕ) : TopologicalSpace.Opens (Plane d) :=
  ⟨⋃ n, (base d ∪ neck d n ∪ room d n),isOpen_iUnion (fun _ =>
    ((box_open _ _ _ _).union (box_open _ _ _ _)).union (box_open _ _ _ _))⟩

theorem connected (d : ℕ) : IsConnected (domain d : Set (Plane d)) := by
  have hb : point d (1/2) (-1/2) ∈ base d := mem_point (by norm_num) (by norm_num)
  refine ⟨⟨_,mem_iUnion.mpr ⟨0,Or.inl (Or.inl hb)⟩⟩,isPreconnected_iUnion
    ⟨_,mem_iInter.mpr fun _ => Or.inl (Or.inl hb)⟩ ?_⟩
  intro n
  obtain ⟨h,h',hp,hu⟩ := bounds n
  have hv : r n^2 < 1 := by nlinarith
  have hs := sq_pos_of_pos hp
  have ha : point d (x n) (-(r n^2)/2) ∈ base d :=
    mem_point ⟨h,by linarith⟩ ⟨by linarith,by linarith⟩
  have ht : point d (x n) (-(r n^2)/2) ∈ neck d n :=
    mem_point ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  have hl : point d (x n) (5*r n/2) ∈ neck d n :=
    mem_point ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  have hr : point d (x n) (5*r n/2) ∈ room d n :=
    mem_point ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
  exact IsPreconnected.union _ (Or.inr hl) hr
    (IsPreconnected.union _ ha ht (box_pre _ _ _ _) (box_pre _ _ _ _)) (box_pre _ _ _ _)
end RitzPk.PassageV09
