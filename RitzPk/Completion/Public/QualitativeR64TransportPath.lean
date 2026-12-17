import RitzPk.Completion.Public.QualitativeR64TransportStep

/-!
# Uniform two-sided perturbations of a Lipschitz height

Lower both heights to the same graph. The second ambient motion is
then used in reverse. This avoids any requirement on the sign of the
height error or smallness of its Lipschitz constant.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev Set Metric FixedFlowHeight
open scoped Classical NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {h u : E d → ℝ} {L : ℝ≥0}

namespace FibreMove

private theorem path_data (H : P.TubeHeight h L) (U : P.TubeHeight u L)
    {c : ℝ} (hsmall : c ≤ P.lower/2)
    (hg : ∀ p ∈ frontier (P.proxy : Set (E d)), 0 ≤ h p-u p ∧ h p-u p ≤ c)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    P.FibreData (fun p => h p-s*(h p-u p)) (fun p => h p-u p) c
      ((L:ℝ)+((L:ℝ)+(L:ℝ))) := by
  let δ := fun p => h p-u p
  have hδ (x) (hx : x ∈ frontier (P.proxy : Set (E d))) (y)
      (hy : y ∈ frontier (P.proxy : Set (E d))) :
      |δ x-δ y| ≤ ((L:ℝ)+(L:ℝ))*dist x y := by
    have h₁ := H.lip.dist_le_mul x hx y hy
    have h₂ := U.lip.dist_le_mul x hx y hy
    rw [Real.dist_eq] at h₁ h₂
    rw [show δ x-δ y = (h x-h y)-(u x-u y) by unfold δ; ring,add_mul]
    exact (abs_sub _ _).trans (add_le_add h₁ h₂)
  refine ⟨hsmall,?_,hg,?_,?_⟩
  · intro p hp
    have hlow := mul_le_of_le_one_left (hg p hp).1 hs.2
    refine ⟨?_,(sub_le_self _ (mul_nonneg hs.1 (hg p hp).1)).trans (H.range p hp).2⟩
    linarith only [hlow,(U.range p hp).1]
  · intro x hx y hy
    have h₁ := H.lip.dist_le_mul x hx y hy
    rw [Real.dist_eq] at h₁
    change |h x-s*δ x-(h y-s*δ y)| ≤ _
    rw [show h x-s*δ x-(h y-s*δ y) = (h x-h y)-s*(δ x-δ y) by ring,add_mul]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg hs.1]
    exact add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hδ x hx y hy))
  · intro x hx y hy
    exact (hδ x hx y hy).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left L.coe_nonneg) dist_nonneg)

set_option maxHeartbeats 1200000 in
/-- The number of steps is fixed by the extension threshold before
choosing either height. The intermediate maps retain the fibre formula. -/
theorem descend (P : FixedFlowHeight Ω) (hd : 0 < d) (L : ℝ≥0) :
    ∃ M : ℝ, 0 < M ∧ ∀ (h u : E d → ℝ) (c : ℝ), 0 ≤ c → c ≤ P.lower/2 →
      P.TubeHeight h L → P.TubeHeight u L →
      (∀ p ∈ frontier (P.proxy : Set (E d)), 0 ≤ h p-u p ∧ h p-u p ≤ c) →
      ∃ W : E d ≃ₜ E d, FibreMove P h u W ∧
        (∀ x, dist (W x) x ≤ M*c) ∧
        (∀ x y, dist (W x) (W y) ≤ M*dist x y) ∧
        (∀ x y, dist (W.symm x) (W.symm y) ≤ M*dist x y) := by
  obtain ⟨K,hK,hbound⟩ := P.motion_bound ((L:ℝ)+((L:ℝ)+(L:ℝ))) (by positivity)
  obtain ⟨a,B,ha,_,hsmall⟩ := P.small_height_move_with_eq hd K hK
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ha
  let N := n+1
  have hN : 0 < (N : ℝ) := by dsimp only [N]; positivity
  have hwidth : 1/(N : ℝ) ≤ a := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using hn.le
  let s := fun j : ℕ => (j : ℝ)/(N : ℝ)
  have hs₀ : s 0 = 0 := by simp [s]
  have hs₁ : s N = 1 := div_self hN.ne'
  have hs (j : ℕ) (hj : j ≤ N) : s j ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg j) hN.le,?_⟩
    exact (div_le_one hN).mpr (by exact_mod_cast hj)
  have hdiff (j : ℕ) : s (j+1)-s j = 1/(N : ℝ) := by
    dsimp only [s]
    rw [Nat.cast_add,Nat.cast_one,add_div,add_sub_cancel_left]
  let M := max ((N : ℝ)*B) ((2 : ℝ)^N)
  have hM : (2 : ℝ)^N ≤ M := le_max_right _ _
  refine ⟨M,lt_of_lt_of_le (by positivity : 0 < (2 : ℝ)^N) hM,?_⟩
  intro h u c hc hc' H U hg
  let δ := fun p => h p-u p
  let g := fun j p => h p-s j*δ p
  have hg₀ : g 0 = h := by funext p; simp [g,hs₀]
  have hg₁ : g N = u := by funext p; simp [g,hs₁,δ]
  have hstep : ∀ j : ℕ, j < N → ∃ W : E d ≃ₜ E d, FibreMove P (g j) (g (j+1)) W ∧
      (∀ x, dist (W x) x ≤ B*c) ∧
      (∀ x y, dist (W x) (W y) ≤ 2*dist x y) ∧
      (∀ x y, dist (W.symm x) (W.symm y) ≤ 2*dist x y) := by
    intro j hj
    let r := s (j+1)-s j
    have hpos : 0 ≤ r := by unfold r; rw [hdiff]; positivity
    have hle : r ≤ a := (hdiff j).le.trans hwidth
    have hr : r ≤ 1 := (sub_le_self _ (hs j hj.le).1).trans (hs (j+1) hj).2
    have D := path_data H U hc' hg _ (hs j hj.le)
    have D' := path_data H U hc' hg _ (hs (j+1) hj)
    have he (p : E d) (_ : p ∈ frontier (P.proxy : Set (E d))) :
        g (j+1) p = g j p-r*δ p := by unfold g r; ring
    have him : P.motion (g j) δ r '' P.subgraph (g j) = P.subgraph (g (j+1)) :=
      D.image (r := r) (u := g (j+1)) (fun _ hp => D'.positive hp) he
    obtain ⟨hm,hres⟩ := hbound (g j) δ c r D hc hpos hr
    obtain ⟨W,hW,hmove,hf,hb,ha⟩ :=
      hsmall r c hpos hle hc _ _ _ him hm hres
    exact ⟨W,of_step D he hW ha,hmove,hf,hb⟩
  obtain ⟨W,hW,hmove,hf,hb⟩ := join P g N B c hstep
  rw [hg₀,hg₁] at hW
  refine ⟨W,hW,?_,?_,?_⟩
  · intro x
    exact (hmove x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hc)
  · intro x y
    exact (hf x y).trans (mul_le_mul_of_nonneg_right hM dist_nonneg)
  · intro x y
    exact (hb x y).trans (mul_le_mul_of_nonneg_right hM dist_nonneg)

end FibreMove

structure GraphTransport (P : FixedFlowHeight Ω) (u : E d → ℝ) (K h : ℝ)
    (W : E d ≃ₜ E d) : Prop where
  image : W '' (Ω : Set (E d)) = P.subgraph u
  fixed : ∀ x ∈ closure (P.proxy : Set (E d)), W x = x
  chart : ∀ x ∈ P.normalizedCylinder,
    W (P.normalizedFlow P.height x) = P.normalizedFlow u x
  move : ∀ x, dist (W x) x ≤ K*h
  forward : ∀ x y, dist (W x) (W y) ≤ K*dist x y
  back : ∀ x y, dist (W.symm x) (W.symm y) ≤ K*dist x y
  positive : ∀ p ∈ frontier (P.proxy : Set (E d)), 0 < u p

namespace GraphTransport
variable {K H : ℝ} {W : E d ≃ₜ E d} (G : GraphTransport P u K H W)
include G

theorem inv_move (x : E d) : dist (W.symm x) x ≤ K*H := by
  have h := G.move (W.symm x)
  rwa [W.apply_symm_apply,dist_comm] at h

theorem isOpen : IsOpen (P.subgraph u) := by
  rw [← G.image]
  exact W.isOpenMap _ Ω.isOpen

theorem frontier_eq :
    frontier (P.subgraph u) = P.cap u '' frontier (P.proxy : Set (E d)) := by
  rw [← G.image,← W.image_frontier,P.boundary_eq,Set.image_image]
  apply Set.image_congr
  intro p hp
  have h := G.chart (p,1) ⟨hp,zero_le_one,le_rfl⟩
  rw [P.normalized_one,P.normalized_one] at h
  exact h

theorem closure_eq :
    closure (P.subgraph u) = closure (P.proxy : Set (E d)) ∪ P.closedStrip u := by
  rw [closure_eq_self_union_frontier,G.frontier_eq]
  have hp := G.positive
  rw [P.strip_eq u hp,closure_eq_self_union_frontier]
  apply Subset.antisymm
  · rintro x ((hc | ⟨w,⟨h₁,h₂,h₃⟩,rfl⟩) | ⟨p,hp',rfl⟩)
    · exact Or.inl (Or.inl hc)
    · exact Or.inr ⟨w,⟨h₁,h₂,h₃.le⟩,rfl⟩
    · exact Or.inr ⟨(p,u p),⟨hp',(hp p hp').le,le_rfl⟩,rfl⟩
  · rintro x ((hc | hx) | ⟨⟨p,t⟩,⟨h₁,h₂,h₃⟩,rfl⟩)
    · exact Or.inl (Or.inl hc)
    · exact Or.inl (Or.inr ⟨(x,0),⟨hx,le_rfl,hp x hx⟩,P.initial x hx⟩)
    change t ≤ u p at h₃
    rcases h₃.lt_or_eq with hlt | rfl
    · exact Or.inl (Or.inr ⟨(p,t),⟨h₁,h₂,hlt⟩,rfl⟩)
    · exact Or.inr ⟨p,h₁,rfl⟩

end GraphTransport
end RitzPk.Completion.Public.QualitativeFlow
