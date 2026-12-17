import RitzPk.WedgeV9Faces
import RitzPk.WedgeV9Nearest
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge.Global
open Polynomial Set Filter Completion Metric
open scoped Topology BigOperators RealInnerProductSpace Classical
variable {q N : ℕ} {a h x : ℝ} {f g : ℝ → ℝ}

def Failure (q : ℕ) (hg : Continuous g) : Prop :=
    let D := Wedge (smooth q).continuous
    ∃ V : Set Space, IsOpen V ∧ (V ∩ frontier (Wedge hg : Set Space)).Nonempty ∧
      ∀ X ∈ V ∩ frontier (Wedge hg : Set Space),
        ∃ n, IsOutwardNormal (Wedge hg) X n ∧
          (∃ Z ∈ frontier (D : Set Space), IsMinOn (dist X) (frontier (D : Set Space)) Z) ∧
          ∀ Z ∈ frontier (D : Set Space), IsMinOn (dist X) (frontier (D : Set Space)) Z →
            0 < Z 1 - trueF q (Z 0) ∧
            ∃ m, IsOutwardNormal D Z m ∧ 1/2 ≤ dist n m

theorem moving_edge (hq : 1 ≤ q) (hn : 8 ≤ N) :
    ∃ (h : ℝ) (g : ℝ → ℝ) (hg : Continuous g), 0 < h ∧ node 0 (q*h) N = 1/2 ∧
      Strips q N h g ∧ Faces q N h g ∧
      caps g = caps (trueF q) ∧
      frontier (Wedge hg : Set Space) = patch g '' rect ∪ lid g '' rect ∪ caps (trueF q) ∧
      (switch (smooth q).continuous hg '' (Wedge (smooth q).continuous : Set Space) = Wedge hg) ∧
      (∀ X ∈ band (trueF q), dist (shear (trueF q) g X) X ≤ (q*h)^(q+1)) ∧
      (∀ (i : Fin N) (Y : ℝ × ℝ), let a := node 0 (q*h) i
        Y.1 ∈ Ioo a (node a h q) → Y.2 ≠ 0 → |Y.2| < 1 →
          ∃ n m, IsOutwardNormal (Wedge hg) (patch g Y) n ∧
            IsOutwardNormal (Wedge (smooth q).continuous) (exactMap q Y) m ∧
            dist n m ≤ 2*((q+1:ℝ)*(q*h)^q)) ∧ Failure q hg := by
  have hN : 0 < N := by omega
  let h := (1:ℝ)/(2*N*q)
  let w := (q:ℝ)*h
  have hh : 0 < h := by unfold h; positivity
  have hw : 0 < w := by unfold w; positivity
  have hl : node 0 w N = 1/2 := by
    simp [node,w,h]
    field_simp
  have hs : w ≤ 1/16 := by
    simp [node] at hl
    nlinarith [show (8:ℝ) ≤ N by exact_mod_cast hn]
  obtain ⟨g,hg,he⟩ : ∃ g, Continuous g ∧ Strips q N h g := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    exact grid q i hh
  have endpts (x : ℝ) (hx : x = 0 ∨ x = 1/2) : g x = trueF q x := by
    obtain ⟨i,hi,hu⟩ := cover hN (a := 0) (w := w)
      (t := x) (by rw [hl]; rcases hx with rfl|rfl <;> norm_num)
    let a := node 0 w i
    change x ∈ Icc a (a+w) at hu
    change g x = x^(q+1)
    rw [he i hi hu]
    change (poly q a h).eval x = _
    rcases hx with hx|hx
    · have h0 : 0 ≤ a := by unfold a node; positivity
      rw [show x = node a h 0 by simp [node]; linarith [hu.1]]
      exact nodal (Nat.zero_le _) _ _
    · have h1 : a+w ≤ 1/2 := (advance 0 w i).symm.le.trans ((mono 0 hw hi).trans hl.le)
      rw [show x = node a h q from show x = a+w by linarith [hu.2]]
      exact nodal le_rfl _ _
  have ce : caps g = caps (trueF q) := by
    ext X
    by_cases hc : X 0 = 0 ∨ X 0 = 1/2
    · simp [caps,band,endpts _ hc]
    · simp only [caps,mem_setOf_eq,hc,and_false]
  refine ⟨h,g,hg,hh,hl,he,faces hq hN hh hl he,ce,by rw [boundary,ce],
    (onto _ _).1,fun X hx => position hh hN hl he X hx.1,?_,?_⟩
  · intro i Y a hx ht hu
    have hb : node a h q ≤ 1/2 := (advance 0 w i).symm.le.trans ((mono 0 hw i.isLt).trans hl.le)
    have ha : 0 ≤ a := by unfold a node; positivity
    have hi : Ioo a (node a h q) ⊆ Ioo (0:ℝ) (1/2) :=
      fun _ h => ⟨ha.trans_lt h.1,h.2.trans_le hb⟩
    have hp : ContDiff ℝ 1 (fun x => (poly q a h).eval x) := by simp only [formula]; fun_prop
    exact ⟨_,_,outward hg hp hi ((he i i.isLt).mono Ioo_subset_Icc_self) Y hx ht hu,
      outward (smooth q).continuous (smooth q) Subset.rfl (fun _ _ => rfl) Y (hi hx) ht hu,
      (matched hh Y (Ioo_subset_Icc_self hx) (decide (0 < Y.2))).2⟩
  · obtain ⟨i,hi,hu⟩ := cover hN (show (1:ℝ)/4 ∈ Icc 0 (node 0 w N) by rw [hl]; norm_num)
    apply full_nearest hq hh _ _ hs hg (he i hi)
    · linarith [hu.2]
    · change node 0 w i + w ≤ 3/8
      linarith [hu.1]

end RitzPk.FitV8.Edge.Global
