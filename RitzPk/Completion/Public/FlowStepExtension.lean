import RitzPk.Completion.Geometry.SecantAmbient
import RitzPk.Completion.Public.FlowContracts
import RitzMain.Realization.HostPerturbationGeometry

/-!
# Ambient transport by finitely many small height changes

A large change in slope is allowed. The local maps must identify the
occupied subgraphs, and only their residual differences must become
small on short time intervals. The displacement tolerance is independent
of the time step. No boundary graph hypothesis enters the extension.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (P : FixedFlowHeight Ω)

theorem small_height_move_with_eq (hd : 0 < d) (K : ℝ) (hK : 0 < K) :
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ (r c : ℝ), 0 ≤ r → r ≤ a → 0 ≤ c →
      ∀ (h u : E d → ℝ) (F : E d → E d), F '' P.subgraph h = P.subgraph u →
        (∀ x ∈ P.subgraph h, dist (F x) x ≤ K*c) →
        (∀ x ∈ P.subgraph h, ∀ y ∈ P.subgraph h,
          dist (F x-x) (F y-y) ≤ K*r*dist x y) →
        ∃ W : E d ≃ₜ E d, W '' P.subgraph h = P.subgraph u ∧
          (∀ x, dist (W x) x ≤ M*c) ∧
          (∀ x y, dist (W x) (W y) ≤ 2*dist x y) ∧
          (∀ x y, dist (W.symm x) (W.symm y) ≤ 2*dist x y) ∧
          EqOn W F (P.subgraph h) := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨B,hB,hext⟩ := exists_bounded_lipschitz_extension_constant (E := E d)
  let M := (B : ℝ)*K
  have hM : 0 < M := mul_pos (show 0 < (B : ℝ) from hB) hK
  refine ⟨(1/2)/M,M,div_pos (by norm_num) hM,hM,?_⟩
  intro r c hr ha hc h u F him hmove hres
  let g : E d → E d := fun x => F x-x
  let b : ℝ≥0 := ⟨K*r,mul_nonneg hK.le hr⟩
  let m : ℝ≥0 := ⟨K*c,mul_nonneg hK.le hc⟩
  have hlip : LipschitzOnWith b g (P.subgraph h) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact hres x hx y hy
  have hnorm : ∀ x ∈ P.subgraph h, ‖g x‖ ≤ (m : ℝ) := by
    intro x hx
    simpa only [dist_eq_norm] using! hmove x hx
  obtain ⟨e,heq,he,hebound⟩ := hext (P.subgraph h) g b m hlip hnorm
  have hhalf : LipschitzWith (1/2 : ℝ≥0) e := by
    apply he.weaken
    change ((B*b : ℝ≥0) : ℝ) ≤ ((1/2 : ℝ≥0) : ℝ)
    rw [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    change (B : ℝ)*(K*r) ≤ 1/2
    rw [← mul_assoc,mul_comm _ r]
    exact (le_div_iff₀ hM).mp ha
  obtain ⟨W,hW,hforward,hback⟩ :=
    RitzMain.Geometry.Collar.exists_halfLipschitz_ambientHomeomorph hhalf
  have hagree (x : E d) (hx : x ∈ P.subgraph h) : W x = F x := by
    rw [hW,heq hx]
    dsimp only [g]
    abel
  refine ⟨W,?_,?_,?_,?_,by intro x hx; exact hagree x hx⟩
  · rw [← him]
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,(hagree x hx).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,hagree x hx⟩
  · intro x
    rw [dist_eq_norm,hW,add_sub_cancel_left]
    apply (hebound x).trans_eq
    rw [NNReal.coe_mul]
    exact (mul_assoc (B : ℝ) K c).symm
  · intro x y
    have h₂ : LipschitzWith (2 : ℝ≥0) W := hforward.weaken (by
      rw [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
      norm_num)
    simpa only [NNReal.coe_ofNat] using h₂.dist_le_mul x y
  · intro x y
    simpa only [NNReal.coe_ofNat] using hback.dist_le_mul x y

/-- The original statement for applications requiring just the image and estimates. -/
theorem small_height_move (hd : 0 < d) (K : ℝ) (hK : 0 < K) :
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ (r c : ℝ), 0 ≤ r → r ≤ a → 0 ≤ c →
      ∀ (h u : E d → ℝ) (F : E d → E d), F '' P.subgraph h = P.subgraph u →
        (∀ x ∈ P.subgraph h, dist (F x) x ≤ K*c) →
        (∀ x ∈ P.subgraph h, ∀ y ∈ P.subgraph h,
          dist (F x-x) (F y-y) ≤ K*r*dist x y) →
        ∃ W : E d ≃ₜ E d, W '' P.subgraph h = P.subgraph u ∧
          (∀ x, dist (W x) x ≤ M*c) ∧
          (∀ x y, dist (W x) (W y) ≤ 2*dist x y) ∧
          (∀ x y, dist (W.symm x) (W.symm y) ≤ 2*dist x y) := by
  obtain ⟨a,M,ha,hM,hstep⟩ := P.small_height_move_with_eq hd K hK
  refine ⟨a,M,ha,hM,?_⟩
  intro r c hr hrc hc h u F him hmove hres
  obtain ⟨W,hW,hm,hf,hb,_⟩ := hstep r c hr hrc hc h u F him hmove hres
  exact ⟨W,hW,hm,hf,hb⟩

/-- The displacement accumulates additively. For the inverse Lipschitz
estimate the order of composition reverses. No consistency of the
individual local descriptions away from their own domains is needed. -/
theorem join_height_steps (D : ℕ → Set (E d)) (N : ℕ) (M c : ℝ)
    (hstep : ∀ j : ℕ, j < N →
      ∃ W : E d ≃ₜ E d, W '' D j = D (j+1) ∧
        (∀ x, dist (W x) x ≤ M*c) ∧
        (∀ x y, dist (W x) (W y) ≤ 2*dist x y) ∧
        (∀ x y, dist (W.symm x) (W.symm y) ≤ 2*dist x y)) :
    ∃ W : E d ≃ₜ E d, W '' D 0 = D N ∧
      (∀ x, dist (W x) x ≤ (N : ℝ)*M*c) ∧
      (∀ x y, dist (W x) (W y) ≤ 2^N*dist x y) ∧
      (∀ x y, dist (W.symm x) (W.symm y) ≤ 2^N*dist x y) := by
  induction N with
  | zero =>
    refine ⟨Homeomorph.refl _,?_,?_,?_,?_⟩
    · change id '' D 0 = D 0
      rw [Set.image_id]
    · intro x
      change dist x x ≤ _
      simp
    · intro x y
      change dist x y ≤ _
      simp
    · intro x y
      change dist x y ≤ _
      simp
  | succ j ih =>
    obtain ⟨V,hV,hv,hf,hb⟩ := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    obtain ⟨U,hU,hu,hf',hb'⟩ := hstep j (Nat.lt_succ_self j)
    refine ⟨V.trans U,?_,?_,?_,?_⟩
    · calc
        _ = U '' (V '' D 0) := by rw [Set.image_image]; rfl
        _ = D (j+1) := by rw [hV,hU]
    · intro x
      calc
        _ ≤ dist (U (V x)) (V x) + dist (V x) x := dist_triangle _ _ _
        _ ≤ M*c + (j : ℝ)*M*c := add_le_add (hu _) (hv _)
        _ = _ := by rw [Nat.cast_succ]; ring
    · intro x y
      calc
        _ ≤ 2*dist (V x) (V y) := hf' _ _
        _ ≤ 2*(2^j*dist x y) := mul_le_mul_of_nonneg_left (hf x y) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
    · intro x y
      calc
        _ ≤ 2^j*dist (U.symm x) (U.symm y) := hb _ _
        _ ≤ 2^j*(2*dist x y) := mul_le_mul_of_nonneg_left (hb' x y) (by positivity)
        _ = _ := by rw [pow_succ]; ring

/-- The number of subdivisions depends only on the common local
constant and dimension. All levels and all admissible height paths can
therefore use the same ambient metric and displacement constants. -/
theorem chain_height_move (hd : 0 < d) (K : ℝ) (hK : 0 < K) :
    ∃ M : ℝ, 0 < M ∧ ∀ (c : ℝ), 0 ≤ c → ∀ (v : ℝ → E d → ℝ),
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc s 1, ∃ F : E d → E d,
        F '' P.subgraph (v s) = P.subgraph (v t) ∧
        (∀ x ∈ P.subgraph (v s), dist (F x) x ≤ K*c) ∧
        (∀ x ∈ P.subgraph (v s), ∀ y ∈ P.subgraph (v s),
          dist (F x-x) (F y-y) ≤ K*(t-s)*dist x y)) →
      ∃ W : E d ≃ₜ E d, W '' P.subgraph (v 0) = P.subgraph (v 1) ∧
        (∀ x, dist (W x) x ≤ M*c) ∧
        (∀ x y, dist (W x) (W y) ≤ M*dist x y) ∧
        (∀ x y, dist (W.symm x) (W.symm y) ≤ M*dist x y) := by
  obtain ⟨a,B,ha,_,hsmall⟩ := P.small_height_move hd K hK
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
  intro c hc v hv
  let D := fun j => P.subgraph (v (s j))
  have hstep : ∀ j : ℕ, j < N →
      ∃ W : E d ≃ₜ E d, W '' D j = D (j+1) ∧
        (∀ x, dist (W x) x ≤ B*c) ∧
        (∀ x y, dist (W x) (W y) ≤ 2*dist x y) ∧
        (∀ x y, dist (W.symm x) (W.symm y) ≤ 2*dist x y) := by
    intro j hj
    have hpos : 0 ≤ s (j+1)-s j := by rw [hdiff]; positivity
    have hle : s (j+1)-s j ≤ a := (hdiff j).le.trans hwidth
    have hnext : s (j+1) ∈ Icc (s j) 1 := ⟨sub_nonneg.mp hpos,(hs (j+1) hj).2⟩
    obtain ⟨F,hF,hmove,hres⟩ := hv (s j) (hs j hj.le) (s (j+1)) hnext
    exact hsmall _ c hpos hle hc _ _ F hF hmove hres
  obtain ⟨W,hW,hmove,hf,hb⟩ := join_height_steps D N B c hstep
  refine ⟨W,?_,?_,?_,?_⟩
  · simpa only [D,hs₀,hs₁] using hW
  · intro x
    exact (hmove x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hc)
  · intro x y
    exact (hf x y).trans (mul_le_mul_of_nonneg_right hM dist_nonneg)
  · intro x y
    exact (hb x y).trans (mul_le_mul_of_nonneg_right hM dist_nonneg)

end RitzPk.Completion.Public.FixedFlowHeight
