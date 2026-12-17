import RitzPk.CornerV5Bellman
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
namespace RitzPk.CornerV5
namespace Form
variable {q : Form} {r z p C : ℝ}

theorem chain_min (hr : 0 < r) (hz : 0 ≤ z) (hc : 0 < q.c)
    (hq : ∀ x y, 0 ≤ q.Q x y) (n : ℕ) :
    (∀ v, q.Z r z n*(v 0)^2 ≤ q.chain r z n v) ∧
    (∀ x, ∃ v, v 0 = x ∧ q.chain r z n v = q.Z r z n*x^2) ∧ 0 ≤ q.Z r z n := by
  induction n with
  | zero => exact ⟨fun _ => le_rfl,fun x => ⟨fun _ => x,rfl,rfl⟩,hz⟩
  | succ n ih =>
    have h := add_pos_of_pos_of_nonneg hc (mul_nonneg hr.le ih.2.2)
    have he (x : ℝ) : q.Q x (q.step r (q.Z r z n)*x) +
        r*q.Z r z n*(q.step r (q.Z r z n)*x)^2 = q.Z r z (n+1)*x^2 := by
      rw [q.complete_square r z n h]
      simp
    refine ⟨fun v => ?_,fun x => ?_,?_⟩
    · rw [chain]
      refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
        (ih.1 (fun i => v (i+1))) hr.le) _)
      rw [← mul_assoc,q.complete_square r z n h]
      exact le_add_of_nonneg_right (mul_nonneg h.le (sq_nonneg _))
    · obtain ⟨v,hv,hc'⟩ := ih.2.1 (q.step r (q.Z r z n)*x)
      let w : ℕ → ℝ := fun i => Nat.casesOn i x v
      refine ⟨w,rfl,?_⟩
      rw [chain]
      change q.Q x (v 0) + r*q.chain r z n v = _
      rw [hv,hc',← mul_assoc,he]
    · have hh := he 1
      simp only [one_pow,mul_one] at hh
      rw [← hh]
      exact add_nonneg (hq _ _) (mul_nonneg (mul_nonneg hr.le ih.2.2) (sq_nonneg _))

theorem amplify (hr : 0 < r) (hr' : 4*r < 1) (hz : 0 ≤ z)
    (hp : 0 < p) (hl : ∀ x y, p*(2*x+y)^2 ≤ q.Q x y) (ht : q.Q 1 (-2) ≤ C)
    (hs : 4*max z (C/(1-4*r)) ≤ p) (n : ℕ) (v : ℕ → ℝ)
    (hv : ∀ w : ℕ → ℝ, w 0 = v 0 → q.chain r z n v ≤ q.chain r z n w) :
    (3/2:ℝ)^n*|v 0| ≤ |v n| := by
  have hc : p ≤ q.c := by simpa [Q] using hl 0 1
  have hm := chain_min hr hz (hp.trans_le hc)
    (fun x y => (mul_nonneg hp.le (sq_nonneg _)).trans (hl x y))
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    let w := fun i => v (i+1)
    have hw := (hm n).1 w
    change q.Z r z n * (v 1)^2 ≤ q.chain r z n w at hw
    obtain ⟨u,hu,hu'⟩ := (hm (n+1)).2.1 (v 0)
    have hle := (hv u hu).trans_eq hu'
    rw [chain] at hle
    have h := add_pos_of_pos_of_nonneg (hp.trans_le hc) (mul_nonneg hr.le (hm n).2.2)
    have hq := q.complete_square r z n h (v 0) (v 1)
    have he : q.Q (v 0) (v 1) + r*q.Z r z n*(v 1)^2 ≤ q.Z r z (n+1)*(v 0)^2 := by
      rw [mul_assoc r]
      exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left hw hr.le) _) hle
    rw [hq] at he
    have hv' : v 1 = q.step r (q.Z r z n)*v 0 := by
      by_contra hn
      exact (not_lt_of_ge he) (lt_add_of_pos_right _ (mul_pos h (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))))
    have htail : ∀ a : ℕ → ℝ, a 0 = w 0 → q.chain r z n w ≤ q.chain r z n a := by
      intro a ha
      apply le_of_mul_le_mul_left _ hr
      apply le_of_add_le_add_left (a:=q.Q (v 0) (v 1))
      have hab := hv (fun i => Nat.casesOn i (v 0) a) rfl
      rw [chain,chain] at hab
      change q.Q (v 0) (v 1) + r*q.chain r z n w ≤ q.Q (v 0) (a 0) + r*q.chain r z n a at hab
      rw [ha] at hab
      exact hab
    refine le_trans ?_ (ih w htail)
    change _ ≤ (3/2:ℝ)^n*|v 1|
    rw [hv',abs_mul,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (step_large hr hr' hz hp hl ht hs n).2 (abs_nonneg _)) (by positivity)
end Form

end RitzPk.CornerV5
