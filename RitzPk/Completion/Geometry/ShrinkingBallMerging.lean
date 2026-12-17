import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.ShrinkingBalls
open Set Metric
open scoped Classical BigOperators

variable {X ι : Type*} [PseudoMetricSpace X]

def DoubledSeparated (s : Finset ι) (c : ι → X) (r : ι → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    Disjoint (closedBall (c i) (2*r i)) (closedBall (c j) (2*r j))

/-- One merger is performed only when the two actual doubled balls
intersect. Its enlarged ball contains each of the two old inner balls. -/
theorem colliding_balls_contained (c : ι → X) (r : ι → ℝ) (i j : ι)
    (hi : 0 < r i) (hj : 0 < r j)
    (hbad : ¬ Disjoint (closedBall (c i) (2*r i))
      (closedBall (c j) (2*r j))) :
    closedBall (c i) (r i) ⊆ closedBall (c i) (3*(r i+r j)) ∧
    closedBall (c j) (r j) ⊆ closedBall (c i) (3*(r i+r j)) := by
  obtain ⟨z,hzi,hzj⟩ := not_disjoint_iff_nonempty_inter.mp hbad
  have hcentres : dist (c j) (c i) ≤ 2*r i+2*r j := by
    have hz₁ : dist z (c i) ≤ 2*r i := hzi
    have hz₂ : dist z (c j) ≤ 2*r j := hzj
    calc
      dist (c j) (c i) ≤ dist (c j) z+dist z (c i) := dist_triangle _ _ _
      _ = dist z (c j)+dist z (c i) := by rw [dist_comm (c j) z]
      _ ≤ 2*r i+2*r j := by linarith
  constructor
  · intro x hx
    change dist x (c i) ≤ _
    have hx' : dist x (c i) ≤ r i := hx
    linarith
  · intro x hx
    change dist x (c i) ≤ _
    have hx' : dist x (c j) ≤ r j := hx
    exact (dist_triangle x (c j) (c i)).trans (by linarith)

/-- Finite merger with a bound on the entire final radius budget. Every
output centre was an input centre, and every old whole ball has one
containing output ball. In particular this does not split an old ball. -/
theorem merge_finite (s : Finset ι) (c : ι → X) (r : ι → ℝ)
    (hr : ∀ i ∈ s, 0 < r i) :
    ∃ t : Finset ι, t ⊆ s ∧ ∃ R : ι → ℝ,
      (∀ i ∈ t, 0 < R i) ∧ DoubledSeparated t c R ∧
      (∀ i ∈ s, ∃ a ∈ t, closedBall (c i) (r i) ⊆ closedBall (c a) (R a)) ∧
      (∑ a ∈ t, R a) ≤ (3 : ℝ)^s.card * ∑ i ∈ s, r i := by
  classical
  suffices h : ∀ n : ℕ, ∀ s : Finset ι, s.card = n →
      ∀ r : ι → ℝ, (∀ i ∈ s, 0 < r i) →
      ∃ t : Finset ι, t ⊆ s ∧ ∃ R : ι → ℝ,
        (∀ i ∈ t, 0 < R i) ∧ DoubledSeparated t c R ∧
        (∀ i ∈ s, ∃ a ∈ t, closedBall (c i) (r i) ⊆ closedBall (c a) (R a)) ∧
        (∑ a ∈ t, R a) ≤ (3 : ℝ)^n * ∑ i ∈ s, r i by
    exact h s.card s rfl r hr
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs r hr
    by_cases hsep : DoubledSeparated s c r
    · refine ⟨s,fun _ h => h,r,hr,hsep,?_,?_⟩
      · intro i hi
        exact ⟨i,hi,Subset.rfl⟩
      · have hsum : 0 ≤ ∑ i ∈ s, r i :=
          Finset.sum_nonneg (fun i hi => (hr i hi).le)
        exact (one_mul _).symm.trans_le
          (mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)) hsum)
    · unfold DoubledSeparated at hsep
      push_neg at hsep
      obtain ⟨i,hi,j,hj,hij,hbad⟩ := hsep
      have hri := hr i hi
      have hrj := hr j hj
      let u := s.erase j
      let r' : ι → ℝ := fun a => if a=i then 3*(r i+r j) else r a
      have hiu : i ∈ u := Finset.mem_erase.mpr ⟨hij,hi⟩
      have hu : u ⊆ s := fun _ ha => (Finset.mem_erase.mp ha).2
      have hcard : u.card+1=s.card := by
        dsimp only [u]
        rw [Finset.card_erase_of_mem hj]
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨j,hj⟩
        omega
      have hlt : u.card<n := by omega
      have hr' : ∀ a ∈ u, 0 < r' a := by
        intro a ha
        by_cases hai : a=i
        · subst a
          simp only [r',if_pos rfl]
          positivity
        · simpa only [r',if_neg hai] using hr a (hu ha)
      have hpair := colliding_balls_contained c r i j (hr i hi) (hr j hj) hbad
      have hcover : ∀ a ∈ s, ∃ b ∈ u,
          closedBall (c a) (r a) ⊆ closedBall (c b) (r' b) := by
        intro a ha
        by_cases haj : a=j
        · subst a
          exact ⟨i,hiu,by simpa only [r',if_pos rfl] using hpair.2⟩
        · have hau : a ∈ u := Finset.mem_erase.mpr ⟨haj,ha⟩
          refine ⟨a,hau,?_⟩
          by_cases hai : a=i
          · subst a
            simpa only [r',if_pos rfl] using hpair.1
          · intro x hx
            simpa only [r',if_neg hai] using hx
      have hbudget : (∑ a ∈ u, r' a) ≤ 3*∑ a ∈ s, r a := by
        let v := u.erase i
        have hv : v ⊆ s := fun a ha => hu (Finset.mem_erase.mp ha).2
        have hrest : (∑ a ∈ v, r' a) = ∑ a ∈ v, r a := by
          apply Finset.sum_congr rfl
          intro a ha
          exact if_neg (Finset.mem_erase.mp ha).1
        have hrest_nonneg : 0 ≤ ∑ a ∈ v, r a :=
          Finset.sum_nonneg (fun a ha => (hr a (hv ha)).le)
        have h₁ := Finset.sum_erase_add u r' hiu
        have h₂ := Finset.sum_erase_add u r hiu
        have h₃ := Finset.sum_erase_add s r hj
        change (∑ a ∈ v, r' a)+r' i=∑ a ∈ u, r' a at h₁
        change (∑ a ∈ v, r a)+r i=∑ a ∈ u, r a at h₂
        change (∑ a ∈ u, r a)+r j=∑ a ∈ s, r a at h₃
        have hri' : r' i=3*(r i+r j) := by simp only [r',if_pos rfl]
        rw [hrest,hri'] at h₁
        linarith
      obtain ⟨t,htu,R,hR,hsepR,hcoverR,hbudgetR⟩ :=
        ih u.card hlt u rfl r' hr'
      refine ⟨t,fun a ha => hu (htu ha),R,hR,hsepR,?_,?_⟩
      · intro a ha
        obtain ⟨b,hbu,hab⟩ := hcover a ha
        obtain ⟨e,het,hbe⟩ := hcoverR b hbu
        exact ⟨e,het,hab.trans hbe⟩
      · calc
          (∑ a ∈ t, R a) ≤ (3 : ℝ)^u.card * ∑ a ∈ u, r' a := hbudgetR
          _ ≤ (3 : ℝ)^u.card * (3*∑ a ∈ s, r a) :=
            mul_le_mul_of_nonneg_left hbudget (by positivity)
          _ = (3 : ℝ)^n * ∑ a ∈ s, r a := by
            have hn : n=u.card+1 := hs.symm.trans hcard.symm
            rw [hn,pow_succ]
            ring

/-- At most N input balls of one positive radius. The output still uses
the input centres, with a radius bound independent of their positions.
The harmless N+1 also covers N=0 with a positive named constant. -/
theorem merge_equal_radius (N : ℕ) (c : Fin N → X) {r : ℝ} (hr : 0 < r) :
    ∃ t : Finset (Fin N), ∃ R : Fin N → ℝ,
      (∀ a ∈ t, 0 < R a) ∧ DoubledSeparated t c R ∧
      (∀ a, ∃ b ∈ t, closedBall (c a) r ⊆ closedBall (c b) (R b)) ∧
      (∀ a ∈ t, R a ≤ ((3 : ℝ)^N*(N+1 : ℕ))*r) := by
  classical
  obtain ⟨t,ht,R,hR,hsep,hcover,hbudget⟩ :=
    merge_finite Finset.univ c (fun _ => r) (fun _ _ => hr)
  refine ⟨t,R,hR,hsep,(fun a => hcover a (Finset.mem_univ a)),?_⟩
  intro a ha
  have hsingle : R a ≤ ∑ b ∈ t, R b :=
    Finset.single_le_sum (fun b hb => (hR b hb).le) ha
  have hsum : (∑ b ∈ t, R b) ≤ (3 : ℝ)^N*((N : ℝ)*r) := by
    simpa only [Finset.card_univ,Fintype.card_fin,Finset.sum_const,nsmul_eq_mul] using hbudget
  apply hsingle.trans (hsum.trans _)
  have hN : (N : ℝ) ≤ (N+1 : ℕ) := by exact_mod_cast Nat.le_succ N
  calc
    (3 : ℝ)^N*((N : ℝ)*r) = ((3 : ℝ)^N*(N : ℝ))*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hN (by positivity)) hr.le

end RitzPk.Completion.Geometry.ShrinkingBalls
