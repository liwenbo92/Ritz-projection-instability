import RitzPk.WedgeV9Grid
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge.Global
open Polynomial Set Filter Completion Metric
open scoped Topology BigOperators RealInnerProductSpace Classical
variable {q N : ℕ} {a h x : ℝ} {f g : ℝ → ℝ}

def shear (f g : ℝ → ℝ) (X : Space) := vec (X 0) (g (X 0) + (X 1 - f (X 0))) (X 2)

theorem inverse (f g : ℝ → ℝ) : Function.LeftInverse (shear g f) (shear f g) := by
  intro X
  ext i
  fin_cases i <;> simp [shear,vec]

def switch (hf : Continuous f) (hg : Continuous g) : Space ≃ₜ Space where
  toFun := shear f g
  invFun := shear g f
  left_inv := inverse f g
  right_inv := inverse g f
  continuous_toFun := by unfold shear; apply continuous_vec <;> fun_prop
  continuous_invFun := by unfold shear; apply continuous_vec <;> fun_prop

theorem onto (hf : Continuous f) (hg : Continuous g) :
    switch hf hg '' (Wedge hf : Set Space) = Wedge hg ∧
    switch hf hg '' frontier (Wedge hf : Set Space) = frontier (Wedge hg : Set Space) := by
  suffices he : switch hf hg '' (Wedge hf : Set Space) = Wedge hg from
    ⟨he,by rw [Homeomorph.image_frontier,he]⟩
  ext X
  rw [← Homeomorph.preimage_symm]
  change ((shear g f X) 0 ∈ Ioo (0:ℝ) (1/2) ∧
    |(shear g f X) 1 - f ((shear g f X) 0)| < (shear g f X) 2 ∧ (shear g f X) 2 < 1) ↔
    X 0 ∈ Ioo (0:ℝ) (1/2) ∧ |X 1 - g (X 0)| < X 2 ∧ X 2 < 1
  simp [shear,vec]

def lid (g : ℝ → ℝ) (Y : ℝ × ℝ) := vec Y.1 (g Y.1 + Y.2) 1
def rect := Icc (0:ℝ) (1/2) ×ˢ Icc (-1:ℝ) 1
def caps (f : ℝ → ℝ) := {Z ∈ band f | Z 0 = 0 ∨ Z 0 = 1/2}

theorem boundary (hf : Continuous f) :
    frontier (Wedge hf : Set Space) = patch f '' rect ∪ lid f '' rect ∪ caps f := by
  ext X
  rw [(Wedge hf).isOpen.frontier_eq,(filled hf).1]
  constructor
  · rintro ⟨h,hn⟩
    by_cases hc : X 0 = 0 ∨ X 0 = 1/2
    · exact Or.inr ⟨h,hc⟩
    left
    have hy : (X 0,X 1-f (X 0)) ∈ rect := ⟨h.1,abs_le.mp (h.2.1.trans h.2.2)⟩
    rcases h.2.2.eq_or_lt with e|e
    · right
      refine ⟨_,hy,?_⟩
      ext i
      fin_cases i
      · rfl
      · exact add_sub_cancel _ _
      · exact e.symm
    have hi : X 0 ∈ Ioo (0:ℝ) (1/2) :=
      ⟨h.1.1.lt_of_ne (Ne.symm fun h => hc (.inl h)),h.1.2.lt_of_ne fun h => hc (.inr h)⟩
    left
    refine ⟨_,hy,?_⟩
    ext i
    fin_cases i
    · rfl
    · exact add_sub_cancel _ _
    · exact h.2.1.antisymm (le_of_not_gt fun ht => hn ⟨hi,ht,e⟩)
  · rintro ((⟨Y,hY,rfl⟩|⟨Y,hY,rfl⟩)|⟨h,hc⟩)
    · rw [← (filled hf).1,← (Wedge hf).isOpen.frontier_eq]
      exact side hf hY
    · have he : |f Y.1 + Y.2 - f Y.1| ≤ 1 := by rw [add_sub_cancel_left]; exact abs_le.mpr hY.2
      exact ⟨⟨hY.1,he,le_rfl⟩,fun h => lt_irrefl _ h.2.2⟩
    · exact ⟨h,fun h => hc.elim h.1.1.ne' h.1.2.ne⟩

theorem position (hh : 0 < h) (hn : 0 < N) (hl : node 0 (q*h) N = 1/2)
    (he : Strips q N h g) (X : Space) (hx : X 0 ∈ Icc (0:ℝ) (1/2)) :
    dist (shear (fun x => x^(q+1)) g X) X ≤ (q*h)^(q+1) := by
  obtain ⟨i,hi,hu⟩ := cover hn (hl.symm ▸ hx : X 0 ∈ Icc (0:ℝ) (node 0 (q*h) N))
  have hr := (rates (q := q) hh hu).1
  have ht : vec (X 0) (X 1) (X 2) = X := by ext i; fin_cases i <;> rfl
  apply le_trans _ hr
  apply le_of_sq_le_sq _ (abs_nonneg _)
  unfold shear
  rw [he i hi hu]
  conv_lhs => arg 1; arg 2; rw [← ht]
  rw [vec_sq,sq_abs]
  unfold sq
  exact le_of_eq (by ring)

end RitzPk.FitV8.Edge.Global
