import RitzPk.FitV8Physical
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge
open Polynomial Set Filter
open scoped Topology BigOperators RealInnerProductSpace
variable {q : ℕ} {a h x : ℝ}

def triangle (a b w : ℝ) (flip : Bool) (p : ℝ × ℝ) :=
  if flip then (a+w*p.2,b+w*(p.1+p.2)) else (a+w*(p.1+p.2),b+w*p.2)

def reference := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}

theorem split (a b : ℝ) {w : ℝ} (hw : 0 < w) :
    (Icc a (a+w) ×ˢ Icc b (b+w)) = ⋃ flip, triangle a b w flip '' reference := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩
    change a ≤ x at hx
    change x ≤ a+w at hx'
    change b ≤ y at hy
    change y ≤ b+w at hy'
    rcases le_total (x-a) (y-b) with h|h
    · refine mem_iUnion.mpr ⟨true,((y-b-(x-a))/w,(x-a)/w),⟨div_nonneg (by linarith) hw.le,
        div_nonneg (by linarith) hw.le,?_⟩,?_⟩
      · dsimp; rw [← add_div,div_le_iff₀ hw]; linarith
      · simp only [triangle,↓reduceIte,Prod.mk.injEq]
        constructor <;> field_simp <;> ring
    · refine mem_iUnion.mpr ⟨false,((x-a-(y-b))/w,(y-b)/w),⟨div_nonneg (by linarith) hw.le,
        div_nonneg (by linarith) hw.le,?_⟩,?_⟩
      · dsimp; rw [← add_div,div_le_iff₀ hw]; linarith
      · simp only [triangle,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq]
        constructor <;> field_simp <;> ring
  · intro he
    obtain ⟨flip,p,⟨hu,hv,ht⟩,hp⟩ := mem_iUnion.mp he
    rw [← hp]
    cases flip <;> simp only [triangle,Bool.false_eq_true,↓reduceIte,mem_prod,mem_Icc] <;>
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> nlinarith

theorem triangle_nodes (hq : 1 ≤ q) (a b h : ℝ) (flip : Bool) {i j : ℕ} (hij : i+j ≤ q) :
    let p : ℝ × ℝ := ((i:ℝ)/q,(j:ℝ)/q)
    let Y := triangle a b (q*h) flip p
    p ∈ reference ∧ stripMap q a h Y = exactMap q Y := by
  intro p Y
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  refine ⟨⟨by unfold p; dsimp; positivity,by unfold p; dsimp; positivity,?_⟩,?_⟩
  · unfold p
    dsimp
    rw [← add_div,div_le_iff₀ hq',one_mul]
    exact_mod_cast hij
  have hn : ∃ l ≤ q, Y.1 = node a h l := by
    cases flip
    · refine ⟨i+j,hij,?_⟩
      simp [Y,triangle,node,p]
      field_simp
    · refine ⟨j,by omega,?_⟩
      simp [Y,triangle,node,p]
      field_simp
  obtain ⟨l,hl,he⟩ := hn
  dsimp only [stripMap,exactMap,patch]
  rw [he,nodal hl]

theorem face_formula (b : ℝ) (hs : b + q*h ≤ 0 ∨ 0 ≤ b) (a : ℝ) :
    ∃ P : ℝ[X], P.natDegree ≤ q ∧ ∃ s : ℝ, (s = -1 ∨ s = 1) ∧
      ∀ Y : ℝ × ℝ, Y.2 ∈ Icc b (b+q*h) →
        stripMap q a h Y = vec Y.1 (P.eval Y.1+Y.2) (s*Y.2) := by
  refine ⟨poly q a h,degree_le _ _ _,?_⟩
  rcases hs with hs|hs
  · refine ⟨-1,Or.inl rfl,fun Y ht => ?_⟩
    rw [stripMap,patch,abs_of_nonpos (ht.2.trans hs),neg_one_mul]
  · refine ⟨1,Or.inr rfl,fun Y ht => ?_⟩
    rw [stripMap,patch,abs_of_nonneg (hs.trans ht.1),one_mul]

end RitzPk.FitV8.Edge
