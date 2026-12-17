import RitzPk.PassageV9Domain
noncomputable section
set_option autoImplicit false
namespace RitzPk.PassageV09
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Geometry Set Metric Filter
open scoped Topology BigOperators RealInnerProductSpace
variable {d n m : ℕ} {p : Plane d}

theorem small (n : ℕ) : r n ^ 2 < r n ∧ r n < 1/2 := by
  obtain ⟨_,h,hp,hu⟩ := bounds n
  constructor <;> nlinarith

theorem location (hp : p ∈ (domain d : Set (Plane d))) (hy : 0 < p 1) :
    ∃ n, |p 0-x n| < r n ∧ (p ∈ neck d n ∨ p ∈ room d n) := by
  obtain ⟨i,(h|h)|h⟩ := mem_iUnion.mp hp
  · exact (hy.not_ge h.2.1.2.le).elim
  · refine ⟨i,abs_lt.mpr ?_,Or.inl h⟩
    constructor <;> linarith [h.1.1,h.1.2,(small i).1]
  · exact ⟨i,abs_lt.mpr ⟨by linarith [h.1.1],by linarith [h.1.2]⟩,Or.inr h⟩

theorem localize (hp : p ∈ (domain d : Set (Plane d))) (hy : 0 < p 1)
    (hx : |p 0-x n| ≤ r n) :
    |p 0-x n| < r n ∧ (p ∈ neck d n ∨ p ∈ room d n) := by
  obtain ⟨m,hm,he⟩ := location hp hy
  rcases lt_trichotomy n m with h|rfl|h
  · linarith [(abs_lt.mp hm).2,(abs_le.mp hx).1,apart h]
  · exact ⟨hm,he⟩
  · linarith [(abs_lt.mp hm).1,(abs_le.mp hx).2,apart h]

theorem bounded (d : ℕ) : Bornology.IsBounded (domain d : Set (Plane d)) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨Real.sqrt (d+2:ℝ),?_⟩
  intro p hp
  have hc (i : Fin (d+2)) : |p i| ≤ 1 := by
    obtain ⟨n,h⟩ := mem_iUnion.mp hp
    obtain ⟨hl,hu,hr,hr'⟩ := bounds n
    have hh := (small n).1
    rcases h with (h|h)|h <;> apply abs_le.mpr <;>
      by_cases hi : i = 0
    all_goals first | subst i; constructor <;> linarith [h.1.1,h.1.2] | skip
    all_goals by_cases hj : i = 1
    all_goals first | subst i; constructor <;> linarith [h.2.1.1,h.2.1.2] | skip
    all_goals exact ⟨by linarith [(h.2.2 i hi hj).1],(h.2.2 i hi hj).2.le⟩
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Fin (d+2), (1:ℝ) := Finset.sum_le_sum (fun i _ => by
      simpa [sq_abs] using pow_le_one₀ (abs_nonneg _) (hc i) (n := 2))
    _ = _ := by simp

theorem no_cross {t : ℝ} (ht : 2*r n^2 ≤ t)
    (hp : p ∈ (domain d : Set (Plane d))) (hc : ball p t ⊆ (domain d : Set (Plane d)))
    (hx : |p 0-x n| ≤ r n) (hy : p 1 = r n) : False := by
  have hr := (bounds n).2.2.1
  have hs := sq_pos_of_pos hr
  have hn (z : Plane d) (hz : z ∈ (domain d : Set (Plane d)))
      (h : z 1 = r n) (h' : |z 0-x n| ≤ r n) : z ∈ neck d n := by
    rcases (localize hz (by linarith) h').2 with l|l
    · exact l
    · linarith [l.2.1.1]
  have h := hn p hp hy hx
  let u := if x n ≤ p 0 then x n + r n^2 else x n - r n^2
  let z : Plane d := p + EuclideanSpace.single 0 (u-p 0)
  have hz0 : z 0 = u := by simp [z]
  have hz1 : z 1 = r n := by simp [z,hy]
  have hz : z ∈ ball p t := by
    rw [mem_ball,dist_eq_norm,show z-p = EuclideanSpace.single 0 (u-p 0) by
      unfold z; abel]
    simp only [PiLp.norm_single,Real.norm_eq_abs]
    apply abs_lt.mpr
    unfold u
    split <;> constructor <;> linarith [h.1.1,h.1.2]
  have hm := hn z (hc hz) hz1 (by
    rw [hz0]; apply abs_le.mpr
    unfold u
    split <;> constructor <;> linarith [(small n).1])
  unfold u at hz0
  split at hz0 <;> linarith [hm.1.1,hm.1.2]
end RitzPk.PassageV09
