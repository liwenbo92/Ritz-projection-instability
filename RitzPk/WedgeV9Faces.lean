import RitzPk.WedgeV9Assembly
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge.Global
open Polynomial Set Filter Completion Metric
open scoped Topology BigOperators RealInnerProductSpace Classical
variable {q N : ℕ} {a h x : ℝ} {f g : ℝ → ℝ}

def Faces (q N : ℕ) (h : ℝ) (g : ℝ → ℝ) : Prop :=
  let w := q*h
  (rect = ⋃ i : Fin N, ⋃ j : Fin (4*N), ⋃ e : Bool,
    triangle (node 0 w i) (node (-1) w j) w e '' reference) ∧
  ∀ (i : Fin N) (j : Fin (4*N)) (e : Bool),
    let a := node 0 w i
    let b := node (-1) w j
    let T := triangle a b w e
    (b+w ≤ 0 ∨ 0 ≤ b) ∧
    (∃ P : ℝ[X], P.natDegree ≤ q ∧ ∃ s : ℝ, (s = -1 ∨ s = 1) ∧
      ∀ Y ∈ T '' reference, patch g Y = vec Y.1 (P.eval Y.1 + Y.2) (s*Y.2) ∧
        lid g Y = vec Y.1 (P.eval Y.1 + Y.2) 1) ∧
    ∀ u v : ℕ, u+v ≤ q →
      let Y := T ((u:ℝ)/q,(v:ℝ)/q)
      patch g Y = exactMap q Y ∧ lid g Y = lid (fun x => x^(q+1)) Y

theorem faces (hq : 1 ≤ q) (hn : 0 < N) (hh : 0 < h)
    (hl : node 0 (q*h) N = 1/2) (he : Strips q N h g) : Faces q N h g := by
  let w := (q:ℝ)*h
  have hw : 0 < w := by unfold w; positivity
  have hv : node (-1) w (4*N) = 1 := by
    change node 0 w N = _ at hl
    simp [node] at hl ⊢
    linarith
  have hz : node (-1) w (2*N) = 0 := by
    simp [node] at hv ⊢
    linarith
  have ht (i : Fin N) (j : Fin (4*N)) (e : Bool) :
      triangle (node 0 w i) (node (-1) w j) w e '' reference ⊆
        Icc (node 0 w i) (node 0 w i+w) ×ˢ Icc (node (-1) w j) (node (-1) w j+w) := by
    rw [split _ _ hw]
    exact fun _ h => mem_iUnion.mpr ⟨e,h⟩
  constructor
  · ext Y
    simp only [mem_iUnion]
    constructor
    · intro hY
      obtain ⟨i,hi,hx⟩ := cover hn (show Y.1 ∈ Icc (0:ℝ) (node 0 w N) by rw [show node 0 w N = 1/2 from hl]; exact hY.1)
      obtain ⟨j,hj,hy⟩ := cover (by omega : 0 < 4*N)
        (show Y.2 ∈ Icc (-1:ℝ) (node (-1) w (4*N)) by rw [hv]; exact hY.2)
      refine ⟨⟨i,hi⟩,⟨j,hj⟩,?_⟩
      apply mem_iUnion.mp
      rw [← split _ _ hw]
      exact ⟨hx,hy⟩
    · rintro ⟨i,j,e,hy⟩
      obtain ⟨hx,ht'⟩ := ht i j e hy
      refine ⟨⟨(le_add_of_nonneg_right (by positivity)).trans hx.1,hx.2.trans ?_⟩,
        ⟨(le_add_of_nonneg_right (by positivity)).trans ht'.1,ht'.2.trans ?_⟩⟩
      · rw [← hl,← advance]; exact mono _ hw i.isLt
      · rw [← advance]; exact (mono _ hw j.isLt).trans hv.le
  intro i j e a b T
  have hs : b+w ≤ 0 ∨ 0 ≤ b := by
    by_cases hj : j.val < 2*N
    · left; rw [show b+w = node (-1) w (j.val+1) from (advance _ _ _).symm]
      exact (mono _ hw hj).trans hz.le
    · exact Or.inr (hz.ge.trans (mono _ hw (le_of_not_gt hj)))
  have hp (Y) (hY : Y ∈ T '' reference) : g Y.1 = (poly q a h).eval Y.1 :=
    he i i.isLt (ht i j e hY).1
  refine ⟨hs,⟨poly q a h,degree_le _ _ _,?_⟩,?_⟩
  · rcases hs with hs|hs
    · refine ⟨-1,Or.inl rfl,?_⟩
      intro Y hY
      simp [patch,lid,hp Y hY,abs_of_nonpos ((ht i j e hY).2.2.trans hs)]
    · refine ⟨1,Or.inr rfl,?_⟩
      intro Y hY
      simp [patch,lid,hp Y hY,abs_of_nonneg (hs.trans (ht i j e hY).2.1)]
  · intro u v huv Y
    obtain ⟨hn',hn''⟩ := triangle_nodes hq a b h e huv
    have hx : g Y.1 = Y.1^(q+1) := by
      rw [hp Y ⟨_,hn',rfl⟩]
      have hh' := congrArg (fun X : Space => X 1) hn''
      exact add_right_cancel (show (poly q a h).eval Y.1 + Y.2 = Y.1^(q+1) + Y.2 from hh')
    simp [patch,lid,exactMap,hx]
end RitzPk.FitV8.Edge.Global
