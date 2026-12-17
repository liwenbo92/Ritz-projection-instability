import RitzPk.Completion.Geometry.HigherHolder
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Pointwise finite jet bounds for pairing and composition

An outer jet is needed only at the actual image point. The inner map
may have an unbounded constant term. Compact balls enter only for the
fixed maps pairing and composing linear operators. Their radii depend
on earlier jet bounds, independently of the point and the functions.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.FilteredLift
open RitzPk.Completion.Geometry Set Filter Metric
open scoped Classical Topology

section Bounds

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} {A B : ℝ} {f g : X → V} {x : X}

/-- All derivatives through the indicated finite order, including the value. -/
def JetBall (n : ℕ) (C : ℝ) (f : X → V) (x : X) : Prop :=
  ContDiffAt ℝ n f x ∧ ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ C

/-- The inner function of a composition only needs derivative bounds
of positive order. At order zero this asks for continuity alone. -/
def JetTail (n : ℕ) (C : ℝ) (f : X → V) (x : X) : Prop :=
  ContDiffAt ℝ n f x ∧ ∀ j : ℕ, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f x‖ ≤ C

theorem JetBall.value (h : JetBall n A f x) : ‖f x‖ ≤ A := by
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map]
    using h.2 0 (Nat.zero_le _)

theorem JetBall.tail (h : JetBall n A f x) : JetTail n A f x :=
  ⟨h.1,fun j _ hj => h.2 j hj⟩

theorem JetBall.mono (h : JetBall n A f x) (hAB : A ≤ B) : JetBall n B f x :=
  ⟨h.1,fun j hj => (h.2 j hj).trans hAB⟩

theorem JetTail.mono (h : JetTail n A f x) (hAB : A ≤ B) : JetTail n B f x :=
  ⟨h.1,fun j hpos hj => (h.2 j hpos hj).trans hAB⟩

theorem JetTail.lower (h : JetTail (n+1) A f x) : JetTail n A f x :=
  ⟨h.1.of_le (by exact_mod_cast Nat.le_succ n),
    fun j hpos hj => h.2 j hpos (hj.trans (Nat.le_succ n))⟩

theorem JetBall.lower (h : JetBall (n+1) A f x) : JetBall n A f x :=
  ⟨h.1.of_le (by exact_mod_cast Nat.le_succ n),
    fun j hj => h.2 j (hj.trans (Nat.le_succ n))⟩

theorem JetBall.congr (h : JetBall n A f x) (he : g =ᶠ[𝓝 x] f) : JetBall n A g x := by
  refine ⟨h.1.congr_of_eventuallyEq he,?_⟩
  intro j hj
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he j).self_of_nhds]
  exact h.2 j hj

theorem JetTail.derivative (h : JetTail (n+1) A f x) : JetBall n A (fderiv ℝ f) x := by
  refine ⟨HigherHolder.derivative h.1,?_⟩
  intro j hj
  simpa only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map]
    using h.2 (j+1) (Nat.succ_pos j) (Nat.succ_le_succ hj)

theorem JetBall.derivative (h : JetBall (n+1) A f x) : JetBall n A (fderiv ℝ f) x :=
  h.tail.derivative

theorem JetTail.of_derivative (hr : ContDiffAt ℝ (↑(n+1 : ℕ)) f x)
    (hd : JetBall n A (fderiv ℝ f) x) : JetTail (n+1) A f x := by
  refine ⟨hr,?_⟩
  intro j hj hle
  cases j with
  | zero => omega
  | succ j =>
    simpa only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map]
      using hd.2 j (Nat.le_of_succ_le_succ hle)

theorem JetBall.of_value (hr : ContDiffAt ℝ (↑(0 : ℕ)) f x) (h : ‖f x‖ ≤ A) :
    JetBall 0 A f x := by
  refine ⟨hr,?_⟩
  intro j hj
  have hj' : j = 0 := by omega
  subst j
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map]
    using h

theorem JetBall.of_derivative (hr : ContDiffAt ℝ (↑(n+1 : ℕ)) f x)
    (h : ‖f x‖ ≤ A) (hd : JetBall n B (fderiv ℝ f) x) :
    JetBall (n+1) (max A B) f x := by
  refine ⟨hr,?_⟩
  intro j hj
  cases j with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map]
      using h.trans (le_max_left A B)
  | succ j =>
    exact ((JetTail.of_derivative hr hd).2 (j+1) (Nat.succ_pos j) hj).trans (le_max_right _ _)

end Bounds

/-- Compactness of the estimation set suffices. No extension of the
bounds to a neighborhood or to a convex hull is required. -/
theorem compact_ball (n : ℕ) {X V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set X} (hK : IsCompact K) (f : X → V)
    (hf : ∀ x ∈ K, ContDiffAt ℝ n f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, JetBall n C f x := by
  induction n generalizing V with
  | zero =>
    have hc : ContinuousOn f K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
    intro x hx
    exact JetBall.of_value (hf x hx) ((hB x hx).trans (le_max_right _ _))
  | succ n ih =>
    have hc : ContinuousOn f K := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
    obtain ⟨C,hC,hd⟩ := ih (fderiv ℝ f) (fun x hx => HigherHolder.derivative (hf x hx))
    exact ⟨max B C,hC.trans_le (le_max_right _ _),
      fun x hx => JetBall.of_derivative (hf x hx) (hB x hx) (hd x hx)⟩

/-- The two constants are chosen before either input function.
The spaces change when the derivative is taken. -/
private def BallLaws (n : ℕ) : Prop :=
  ∀ (X V W : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∃ C : ℝ, 0 < C ∧ ∀ (f : X → V) (g : X → W) (x : X),
        JetBall n A f x → JetBall n B g x → JetBall n C (fun y => (f y,g y)) x) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (f : X → V) (g : V → W) (x : X),
        JetTail n A f x → JetBall n B g (f x) → JetBall n C (g ∘ f) x)

/-- Apply the induction hypothesis to one fixed smooth map of jet data.
Its domain is finite dimensional, so the closed ball is compact. -/
private theorem smooth_output {n : ℕ} (ih : BallLaws n) (X : Type) {V W : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : ℝ) (hA : 0 ≤ A) (g : V → W) (hg : ContDiff ℝ n g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : X → V) (x : X),
      JetBall n A f x → JetBall n C (g ∘ f) x := by
  obtain ⟨B,hB,hjet⟩ := compact_ball n (isCompact_closedBall (0 : V) A) g
    (fun _ _ => hg.contDiffAt)
  obtain ⟨C,hC,h⟩ := (ih X V W A B hA hB.le).2
  refine ⟨C,hC,?_⟩
  intro f x hf
  have hx : f x ∈ closedBall (0 : V) A := by
    simpa only [mem_closedBall,dist_zero_right] using hf.value
  exact h f g x hf.tail (hjet _ hx)

set_option maxHeartbeats 1800000 in
private theorem ball_laws (n : ℕ) : BallLaws n := by
  induction n with
  | zero =>
    intro X V W _ _ _ _ _ _ _ _ _ A B hA hB
    constructor
    · refine ⟨max 1 (max A B),zero_lt_one.trans_le (le_max_left _ _),?_⟩
      intro f g x hf hg
      refine JetBall.of_value (hf.1.prodMk hg.1) ?_
      change ‖(f x,g x)‖ ≤ _
      rw [Prod.norm_def]
      exact (max_le_max hf.value hg.value).trans (le_max_right _ _)
    · refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
      intro f g x hf hg
      exact JetBall.of_value (hg.1.comp x hf.1) (hg.value.trans (le_max_right _ _))
  | succ n ih =>
    intro X V W _ _ _ _ _ _ _ _ _ A B hA hB
    constructor
    · let L : ((X →L[ℝ] V) × (X →L[ℝ] W)) →ₗ[ℝ] (X →L[ℝ] V × W) :=
        { toFun := fun p => p.1.prod p.2
          map_add' := by intros; ext <;> rfl
          map_smul' := by intros; ext <;> rfl }
      obtain ⟨D,hD,hpair⟩ := (ih X (X →L[ℝ] V) (X →L[ℝ] W) A B hA hB).1
      obtain ⟨C,hC,hpost⟩ := smooth_output ih X D hD.le
        (fun p : (X →L[ℝ] V) × (X →L[ℝ] W) => L p) L.toContinuousLinearMap.contDiff
      refine ⟨max (max A B) C,hC.trans_le (le_max_right _ _),?_⟩
      intro f g x hf hg
      have hv : ‖(f x,g x)‖ ≤ max A B := by
        rw [Prod.norm_def]
        exact max_le_max hf.value hg.value
      refine JetBall.of_derivative (hf.1.prodMk hg.1) hv ?_
      have hp := hpair (fderiv ℝ f) (fderiv ℝ g) x hf.derivative hg.derivative
      apply (hpost _ x hp).congr
      filter_upwards [HigherHolder.diff hf.1,HigherHolder.diff hg.1] with y hy hy'
      exact (hy.hasFDerivAt.prodMk hy'.hasFDerivAt).fderiv
    · let chain : (V →L[ℝ] W) × (X →L[ℝ] V) → (X →L[ℝ] W) :=
        fun p => p.1.comp p.2
      have hchain : ContDiff ℝ n chain := by
        unfold chain
        exact contDiff_fst.clm_comp contDiff_snd
      obtain ⟨D,hD,hcomp⟩ := (ih X V (V →L[ℝ] W) A B hA hB).2
      obtain ⟨P,hP,hpair⟩ := (ih X (V →L[ℝ] W) (X →L[ℝ] V) D A hD.le hA).1
      obtain ⟨C,hC,hpost⟩ := smooth_output ih X P hP.le chain hchain
      refine ⟨max B C,hC.trans_le (le_max_right _ _),?_⟩
      intro f g x hf hg
      refine JetBall.of_derivative (hg.1.comp x hf.1) hg.value ?_
      have hd := hcomp f (fderiv ℝ g) x hf.lower hg.derivative
      have hp := hpair (fderiv ℝ g ∘ f) (fderiv ℝ f) x hd hf.derivative
      apply (hpost _ x hp).congr
      filter_upwards [HigherHolder.diff hf.1,
        hf.1.continuousAt.eventually (HigherHolder.diff hg.1)] with y hy hy'
      exact (hy'.hasFDerivAt.comp y hy.hasFDerivAt).fderiv

theorem pair_ball (n : ℕ) (X V W : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : X → V) (g : X → W) (x : X),
      JetBall n A f x → JetBall n B g x → JetBall n C (fun y => (f y,g y)) x :=
  (ball_laws n X V W A B hA hB).1

theorem comp_tail (n : ℕ) (X V W : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : X → V) (g : V → W) (x : X),
      JetTail n A f x → JetBall n B g (f x) → JetBall n C (g ∘ f) x :=
  (ball_laws n X V W A B hA hB).2

theorem comp_ball (n : ℕ) (X V W : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : X → V) (g : V → W) (x : X),
      JetBall n A f x → JetBall n B g (f x) → JetBall n C (g ∘ f) x := by
  obtain ⟨C,hC,h⟩ := comp_tail n X V W A B hA hB
  exact ⟨C,hC,fun f g x hf hg => h f g x hf.tail hg⟩

end RitzPk.Completion.Public.FilteredLift
