import RitzPk.WedgeV9Domain
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge.Global
open Polynomial Set Filter Completion Metric
open scoped Topology BigOperators RealInnerProductSpace Classical
variable {q N : ℕ} {a h x : ℝ} {f g : ℝ → ℝ}

def Strips (q N : ℕ) (h : ℝ) (g : ℝ → ℝ) := ∀ i : ℕ, i < N →
  EqOn g (fun x => (poly q (node 0 (q*h) i) h).eval x)
    (Icc (node 0 (q*h) i) (node (node 0 (q*h) i) h q))

theorem advance (a h : ℝ) (i : ℕ) : node a h (i+1) = node a h i + h := by
  simp [node,add_mul,add_assoc]

theorem mono (a : ℝ) (hh : 0 < h) : Monotone (node a h) :=
  fun _ _ hle => add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hh.le)

theorem grid (q N : ℕ) (hh : 0 < h) : ∃ g, Continuous g ∧ Strips q (N+1) h g := by
  induction N with
  | zero =>
    refine ⟨_, (poly q (node 0 (q*h) 0) h).continuous,?_⟩
    intro i hi
    rw [show i = 0 by omega]
    exact fun _ _ => rfl
  | succ N ih =>
    obtain ⟨g,hg,he⟩ := ih
    let w := (q:ℝ)*h
    let c := node 0 w (N+1)
    let p := poly q c h
    have hc : c = node (node 0 w N) h q := advance _ _ _
    have hj : g c = p.eval c := by
      have hl : node 0 w N ≤ c := by rw [hc]; exact le_add_of_nonneg_right (by positivity)
      rw [he N (by omega) (show c ∈ Icc _ _ from ⟨hl,hc.le⟩)]
      refine Eq.trans ?_ (Eq.trans (b := c^(q+1)) rfl ?_)
      · rw [hc]; exact nodal le_rfl _ _
      · simpa [p,node] using (nodal (q := q) (Nat.zero_le _) c h).symm
    refine ⟨fun x => if x ≤ c then g x else p.eval x,
      Continuous.if_le hg p.continuous continuous_id continuous_const (fun x e => ?_),?_⟩
    · exact (show x = c from e) ▸ hj
    intro i hi x hx
    by_cases h' : i < N+1
    · have hl : x ≤ c := hx.2.trans (by
        change node 0 w i + w ≤ node 0 w (N+1)
        rw [← advance]
        unfold node
        gcongr; omega)
      exact (if_pos hl).trans (he i h' hx)
    have e : i = N+1 := by omega
    subst i
    have hl : c ≤ x := hx.1
    change (if x ≤ c then g x else p.eval x) = p.eval x
    split
    · rwa [le_antisymm ‹x ≤ c› hl]
    · rfl

theorem cover {w t : ℝ} (hn : 0 < N) (ht : t ∈ Icc a (node a w N)) :
    ∃ i : ℕ, i < N ∧ t ∈ Icc (node a w i) (node a w i + w) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases he : node a w N ≤ t
    · exact ⟨N,by omega,he,by rw [← advance]; exact ht.2⟩
    have hN : N ≠ 0 := by rintro rfl; simp [node] at he; exact he.not_ge ht.1
    obtain ⟨i,hi,hx⟩ := ih (by omega) ⟨ht.1,le_of_not_ge he⟩
    exact ⟨i,by omega,hx⟩
end RitzPk.FitV8.Edge.Global
