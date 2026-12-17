import RitzPk.Completion.Public.FlowContracts

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev Set Metric
open scoped NNReal Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (P : FixedFlowHeight Ω)

def strip (h : E d → ℝ) : Set (E d × ℝ) :=
  {x | x.1 ∈ frontier (P.proxy : Set (E d)) ∧ 0 ≤ x.2 ∧ x.2 < h x.1}

def weight (h δ : E d → ℝ) (x : E d × ℝ) : ℝ := x.2 * δ x.1 / h x.1

def lowerPoint (h δ : E d → ℝ) (r : ℝ) (x : E d × ℝ) : E d × ℝ :=
  (x.1,x.2-r*weight h δ x)

def weightCost (L : ℝ) : ℝ := (P.upper*L+P.upper+L*P.upper)/(P.lower/2)

theorem weightCost_nonneg {L : ℝ} (hL : 0 ≤ L) : 0 ≤ P.weightCost L := by
  have hu := P.lower_pos.trans_le P.lower_upper
  have hl := P.lower_pos
  unfold weightCost
  positivity

/-- Only the current height h and the original total deficit δ enter.
The step size r is deliberately absent. -/
structure FibreData (h δ : E d → ℝ) (c L : ℝ) : Prop where
  small : c ≤ P.lower/2
  range : ∀ p ∈ frontier (P.proxy : Set (E d)), P.lower/2 ≤ h p ∧ h p ≤ P.upper
  deficit : ∀ p ∈ frontier (P.proxy : Set (E d)), 0 ≤ δ p ∧ δ p ≤ c
  heightLip : ∀ p ∈ frontier (P.proxy : Set (E d)), ∀ q ∈ frontier (P.proxy : Set (E d)),
    |h p-h q| ≤ L*dist p q
  gapLip : ∀ p ∈ frontier (P.proxy : Set (E d)), ∀ q ∈ frontier (P.proxy : Set (E d)),
    |δ p-δ q| ≤ L*dist p q

namespace FibreData
variable {P} {h δ : E d → ℝ} {c L : ℝ} (V : P.FibreData h δ c L)

include V in
theorem positive {p : E d} (hp : p ∈ frontier (P.proxy : Set (E d))) : 0 < h p :=
  (half_pos P.lower_pos).trans_le (V.range p hp).1

include V in
theorem cylinder {x : E d × ℝ} (hx : x ∈ P.strip h) :
    x ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (0:ℝ) P.upper :=
  ⟨hx.1,hx.2.1,hx.2.2.le.trans (V.range _ hx.1).2⟩

include V in
theorem weight_bounds {x : E d × ℝ} (hx : x ∈ P.strip h) :
    0 ≤ weight h δ x ∧ weight h δ x ≤ x.2 ∧ weight h δ x ≤ c := by
  obtain ⟨hp,ht,hlt⟩ := hx
  have hh := V.positive hp
  obtain ⟨hd,hc⟩ := V.deficit _ hp
  unfold weight
  refine ⟨div_nonneg (mul_nonneg ht hd) hh.le,(div_le_iff₀ hh).mpr ?_,?_⟩
  · exact mul_le_mul_of_nonneg_left (hc.trans (V.small.trans (V.range _ hp).1)) ht
  · refine le_trans ?_ hc
    exact (div_le_iff₀ hh).mpr ((mul_le_mul_of_nonneg_right hlt.le hd).trans_eq (mul_comm _ _))

include V in
theorem identity {x : E d × ℝ} (hx : x ∈ P.strip h) :
    h x.1 * weight h δ x = x.2 * δ x.1 := by
  unfold weight
  rw [mul_comm,div_mul_cancel₀ _ (V.positive hx.1).ne']

include V in
theorem weight_lipschitz (hL : 0 ≤ L) {x y : E d × ℝ}
    (hx : x ∈ P.strip h) (hy : y ∈ P.strip h) :
    dist (weight h δ x) (weight h δ y) ≤ P.weightCost L*dist x y := by
  have hd : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have ht : |x.2-y.2| ≤ dist x y := by
    rw [← Real.dist_eq,Prod.dist_eq]
    exact le_max_right _ _
  have hh := (V.heightLip _ hx.1 _ hy.1).trans (mul_le_mul_of_nonneg_left hd hL)
  have hδ := (V.gapLip _ hx.1 _ hy.1).trans (mul_le_mul_of_nonneg_left hd hL)
  have hU := P.lower_pos.trans_le P.lower_upper
  have hx' := V.cylinder hx
  have hy' := V.cylinder hy
  have hw := V.weight_bounds hy
  have h1 : |x.2*(δ x.1-δ y.1)| ≤ P.upper*(L*dist x y) := by
    rw [abs_mul,abs_of_nonneg hx.2.1]
    exact mul_le_mul hx'.2.2 hδ (abs_nonneg _) hU.le
  have h2 : |(x.2-y.2)*δ y.1| ≤ dist x y*P.upper := by
    rw [abs_mul,abs_of_nonneg (V.deficit _ hy.1).1]
    have hdy : δ y.1 ≤ P.upper :=
      (V.deficit _ hy.1).2.trans (V.small.trans ((V.range _ hy.1).1.trans (V.range _ hy.1).2))
    exact mul_le_mul ht hdy (V.deficit _ hy.1).1 dist_nonneg
  have h3 : |(h x.1-h y.1)*weight h δ y| ≤ L*dist x y*P.upper := by
    rw [abs_mul,abs_of_nonneg hw.1]
    exact mul_le_mul hh (hw.2.1.trans hy'.2.2) hw.1 (mul_nonneg hL dist_nonneg)
  have hi : h x.1 * (weight h δ x-weight h δ y) =
      x.2*(δ x.1-δ y.1)+(x.2-y.2)*δ y.1-(h x.1-h y.1)*weight h δ y := by
    calc
      _ = h x.1 * weight h δ x - h y.1 * weight h δ y -
          (h x.1-h y.1)*weight h δ y := by ring
      _ = _ := by rw [V.identity hx,V.identity hy]; ring
  rw [Real.dist_eq,weightCost,div_mul_eq_mul_div]
  apply (le_div_iff₀ (half_pos P.lower_pos)).mpr
  calc
    _ ≤ |weight h δ x-weight h δ y| *h x.1 :=
      mul_le_mul_of_nonneg_left (V.range _ hx.1).1 (abs_nonneg _)
    _ = |h x.1*(weight h δ x-weight h δ y)| := by
      rw [abs_mul,abs_of_pos (V.positive hx.1),mul_comm]
    _ ≤ P.upper*(L*dist x y)+dist x y*P.upper+L*dist x y*P.upper := by
      rw [hi]
      exact (abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    _ = _ := by ring

include V in
theorem onto {u : E d → ℝ} {r : ℝ}
    (hu : ∀ p ∈ frontier (P.proxy : Set (E d)), 0 < u p)
    (he : ∀ p ∈ frontier (P.proxy : Set (E d)), u p = h p-r*δ p) :
    lowerPoint h δ r '' P.strip h = P.strip u := by
  have form (x : E d × ℝ) (hx : x.1 ∈ frontier (P.proxy : Set (E d))) :
      lowerPoint h δ r x = (x.1,x.2*u x.1/h x.1) := by
    rw [he _ hx]
    refine Prod.ext ?_ ?_
    · rfl
    change x.2-r*(x.2*δ x.1/h x.1) = x.2*(h x.1-r*δ x.1)/h x.1
    rw [← mul_div_assoc,eq_div_iff (V.positive hx).ne',sub_mul,
      div_mul_cancel₀ _ (V.positive hx).ne']
    ring
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [form x hx.1]
    exact ⟨hx.1,div_nonneg (mul_nonneg hx.2.1 (hu _ hx.1).le) (V.positive hx.1).le,
      (div_lt_iff₀ (V.positive hx.1)).mpr
        ((mul_lt_mul_of_pos_right hx.2.2 (hu _ hx.1)).trans_eq (mul_comm _ _))⟩
  · intro x hx
    let y := (x.1,x.2*h x.1/u x.1)
    have h₁ := V.positive hx.1
    have h₂ := hu _ hx.1
    refine ⟨y,⟨hx.1,div_nonneg (mul_nonneg hx.2.1 h₁.le) h₂.le,
      (div_lt_iff₀ h₂).mpr ((mul_lt_mul_of_pos_right hx.2.2 h₁).trans_eq (mul_comm _ _))⟩,?_⟩
    rw [form y hx.1]
    refine Prod.ext ?_ ?_
    · rfl
    change x.2*h x.1/u x.1*u x.1/h x.1 = x.2
    rw [div_mul_cancel₀ _ h₂.ne',mul_div_cancel_right₀ _ h₁.ne']

end FibreData
end RitzPk.Completion.Public.FixedFlowHeight
