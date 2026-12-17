import RitzPk.Completion.Public.RegularFilteredComposition
import RitzPk.Completion.Public.RegularFilteredReciprocal

/-!
# Comparing two finite jets through composition

The pair may come from different maps at different points. The parameter
t is a common error scale. The estimates are linear in t, so a Hölder
exponent is never multiplied by another Hölder exponent. No value bound
is needed for the inner map.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzPk.Completion.Geometry Set Filter Metric
open RitzMain.Analysis.Sobolev
open scoped Classical Topology

section TwoPoints

variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : ℕ} {A B t : ℝ} {f g u v : X → V} {x y : X}

/-- Only positive orders enter the comparison. -/
structure TailPair (n : ℕ) (A t : ℝ) (f : X → V) (x : X) (g : X → V) (y : X) : Prop where
  left : JetTail n A f x
  right : JetTail n A g y
  delta : ∀ j : ℕ, 1 ≤ j → j ≤ n →
    ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g y‖ ≤ A*t

/-- Include both values and their difference. -/
structure BallPair (n : ℕ) (A t : ℝ) (f : X → V) (x : X) (g : X → V) (y : X) : Prop where
  left : JetBall n A f x
  right : JetBall n A g y
  delta : ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j f x - iteratedFDeriv ℝ j g y‖ ≤ A*t

theorem BallPair.tail (p : BallPair n A t f x g y) : TailPair n A t f x g y :=
  ⟨p.left.tail,p.right.tail,fun j _ hj => p.delta j hj⟩

theorem BallPair.dist_le (p : BallPair n A t f x g y) : dist (f x) (g y) ≤ A*t := by
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
    LinearIsometryEquiv.norm_map,dist_eq_norm] using p.delta 0 (Nat.zero_le _)

theorem BallPair.congr (p : BallPair n A t f x g y) (h : u =ᶠ[𝓝 x] f)
    (h' : v =ᶠ[𝓝 y] g) : BallPair n A t u x v y := by
  refine ⟨p.left.congr h,p.right.congr h',?_⟩
  intro j hj
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h j).self_of_nhds,
    (Filter.EventuallyEq.iteratedFDeriv ℝ h' j).self_of_nhds]
  exact p.delta j hj

theorem TailPair.lower (p : TailPair (n+1) A t f x g y) : TailPair n A t f x g y :=
  ⟨p.left.lower,p.right.lower,fun j hj h => p.delta j hj (h.trans (Nat.le_succ n))⟩

private theorem succ_distance (f g : X → V) (x y : X) (j : ℕ) :
    ‖iteratedFDeriv ℝ (j+1) f x - iteratedFDeriv ℝ (j+1) g y‖ =
      ‖iteratedFDeriv ℝ j (fderiv ℝ f) x - iteratedFDeriv ℝ j (fderiv ℝ g) y‖ := by
  simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, ← dist_eq_norm]
  exact (continuousMultilinearCurryRightEquiv' ℝ j X V).symm.isometry.dist_eq _ _

theorem TailPair.derivative (p : TailPair (n+1) A t f x g y) :
    BallPair n A t (fderiv ℝ f) x (fderiv ℝ g) y := by
  refine ⟨p.left.derivative,p.right.derivative,?_⟩
  intro j hj
  rw [← succ_distance f g x y j]
  exact p.delta (j+1) (Nat.succ_pos j) (Nat.succ_le_succ hj)

theorem TailPair.of_derivative (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x)
    (hg : ContDiffAt ℝ (↑(n+1 : ℕ)) g y)
    (p : BallPair n A t (fderiv ℝ f) x (fderiv ℝ g) y) :
    TailPair (n+1) A t f x g y := by
  refine ⟨JetTail.of_derivative hf p.left,JetTail.of_derivative hg p.right,?_⟩
  intro j hj hj'
  cases j with
  | zero => omega
  | succ j =>
    rw [succ_distance f g x y j]
    exact p.delta j (Nat.le_of_succ_le_succ hj')

theorem BallPair.of_value (hf : ContDiffAt ℝ (↑(0:ℕ)) f x)
    (hg : ContDiffAt ℝ (↑(0:ℕ)) g y) (hl : ‖f x‖ ≤ A) (hr : ‖g y‖ ≤ A)
    (hd : dist (f x) (g y) ≤ A*t) : BallPair 0 A t f x g y := by
  refine ⟨JetBall.of_value hf hl,JetBall.of_value hg hr,?_⟩
  intro j hj
  have e : j = 0 := by omega
  subst j
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,
    LinearIsometryEquiv.norm_map,dist_eq_norm] using hd

theorem BallPair.of_derivative (ht : 0 ≤ t) (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x)
    (hg : ContDiffAt ℝ (↑(n+1 : ℕ)) g y) (hl : ‖f x‖ ≤ A) (hr : ‖g y‖ ≤ A)
    (hd : dist (f x) (g y) ≤ A*t)
    (p : BallPair n B t (fderiv ℝ f) x (fderiv ℝ g) y) :
    BallPair (n+1) (max A B) t f x g y := by
  refine ⟨JetBall.of_derivative hf hl p.left,JetBall.of_derivative hg hr p.right,?_⟩
  intro j hj
  cases j with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,
      LinearIsometryEquiv.norm_map,dist_eq_norm] using
      hd.trans (mul_le_mul_of_nonneg_right (le_max_left A B) ht)
  | succ j =>
    exact ((TailPair.of_derivative hf hg p).delta (j+1) (Nat.succ_pos _) hj).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)

end TwoPoints

private theorem compact_values {n : ℕ} {X V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set X} (hK : IsCompact K) (A : ℝ) (f : X → V)
    (hf : ∀ x ∈ K, ContDiffAt ℝ (↑(n+1 : ℕ)) f x) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ K, JetBall n C f x) ∧
      ∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → dist x y ≤ A*t → dist (f x) (f y) ≤ C*t := by
  have hloc : LocallyLipschitzOn K f := by
    intro x hx
    obtain ⟨L,U,hU,hL⟩ := (HigherHolder.low (hf x hx)).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩
  obtain ⟨L,hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  obtain ⟨B,hB,hb⟩ := compact_ball n hK f (fun x hx =>
    (hf x hx).of_le (by exact_mod_cast Nat.le_succ n))
  refine ⟨max B ((L:ℝ)*A),hB.trans_le (le_max_left _ _),
    fun x hx => (hb x hx).mono (le_max_left _ _),?_⟩
  intro x hx y hy t ht hd
  apply (hL.dist_le_mul x hx y hy).trans
  exact ((mul_le_mul_of_nonneg_left hd L.coe_nonneg).trans_eq (mul_assoc _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)

/-- One derivative to spare on a fixed compact set gives a uniform
linear comparison even when the compact set is nonconvex. -/
theorem compact_pair (n : ℕ) {X V : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set X} (hK : IsCompact K) (A : ℝ) (f : X → V)
    (hf : ∀ x ∈ K, ContDiffAt ℝ (↑(n+1 : ℕ)) f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 ≤ t → dist x y ≤ A*t →
      BallPair n C t f x f y := by
  induction n generalizing V with
  | zero =>
    obtain ⟨B,hB,hb,hval⟩ := compact_values (n := 0) hK A f hf
    refine ⟨B,hB,?_⟩
    intro x hx y hy t ht hd
    exact BallPair.of_value (hb x hx).1 (hb y hy).1
      (hb x hx).value (hb y hy).value (hval x hx y hy t ht hd)
  | succ n ih =>
    obtain ⟨B,hB,hb⟩ := ih (fderiv ℝ f) (fun x hx => HigherHolder.derivative (hf x hx))
    obtain ⟨D,_,hd,hval⟩ := compact_values (n := n+1) hK A f hf
    refine ⟨max D B,hB.trans_le (le_max_right _ _),?_⟩
    intro x hx y hy t ht he
    exact BallPair.of_derivative ht (hd x hx).1 (hd y hy).1
      (hd x hx).value (hd y hy).value (hval x hx y hy t ht he) (hb x hx y hy t ht he)

private def PairLaws (n : ℕ) : Prop :=
  ∀ (X V W : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A B : ℝ), 0 ≤ A → 0 ≤ B →
      (∃ C : ℝ, 0 < C ∧ ∀ (f f' : X → V) (g g' : X → W) (x y : X) (t : ℝ), 0 ≤ t →
        BallPair n A t f x f' y → BallPair n B t g x g' y →
          BallPair n C t (fun z => (f z,g z)) x (fun z => (f' z,g' z)) y) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ (f f' : X → V) (g g' : V → W) (x y : X) (t : ℝ), 0 ≤ t →
        TailPair n A t f x f' y → BallPair n B t g (f x) g' (f' y) →
          BallPair n C t (g ∘ f) x (g' ∘ f') y)

private theorem pair_post {n : ℕ} (ih : PairLaws n) (X : Type) {V W : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : ℝ) (hA : 0 ≤ A) (g : V → W) (hg : ContDiff ℝ (↑(n+1 : ℕ)) g) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f' : X → V) (x y : X) (t : ℝ), 0 ≤ t →
      BallPair n A t f x f' y → BallPair n C t (g ∘ f) x (g ∘ f') y := by
  obtain ⟨B,hB,hb⟩ := compact_pair n (isCompact_closedBall (0 : V) A) A g
    (fun _ _ => hg.contDiffAt)
  obtain ⟨C,hC,h⟩ := (ih X V W A B hA hB.le).2
  refine ⟨C,hC,?_⟩
  intro f f' x y t ht hf
  have hx : f x ∈ closedBall (0 : V) A := by
    simpa only [mem_closedBall,dist_zero_right] using hf.left.value
  have hy : f' y ∈ closedBall (0 : V) A := by
    simpa only [mem_closedBall,dist_zero_right] using hf.right.value
  exact h f f' g g x y t ht hf.tail (hb _ hx _ hy t ht hf.dist_le)

set_option maxHeartbeats 2400000 in
private theorem pair_laws (n : ℕ) : PairLaws n := by
  induction n with
  | zero =>
    intro X V W _ _ _ _ _ _ _ _ _ A B hA hB
    constructor
    · let C := max 1 (max A B)
      have ha : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      have hb : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      refine ⟨C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
      intro f f' g g' x y t ht hf hg
      refine BallPair.of_value (hf.left.1.prodMk hg.left.1)
        (hf.right.1.prodMk hg.right.1) ?_ ?_ ?_
      · rw [Prod.norm_def]
        exact max_le (hf.left.value.trans ha) (hg.left.value.trans hb)
      · rw [Prod.norm_def]
        exact max_le (hf.right.value.trans ha) (hg.right.value.trans hb)
      · rw [Prod.dist_eq]
        exact max_le (hf.dist_le.trans (mul_le_mul_of_nonneg_right ha ht))
          (hg.dist_le.trans (mul_le_mul_of_nonneg_right hb ht))
    · refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),?_⟩
      intro f f' g g' x y t ht hf hg
      exact BallPair.of_value (hg.left.1.comp x hf.left.1) (hg.right.1.comp y hf.right.1)
        (hg.left.value.trans (le_max_right _ _)) (hg.right.value.trans (le_max_right _ _))
        (hg.dist_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht))
  | succ n ih =>
    intro X V W _ _ _ _ _ _ _ _ _ A B hA hB
    constructor
    · let L : ((X →L[ℝ] V) × (X →L[ℝ] W)) →ₗ[ℝ] (X →L[ℝ] V × W) :=
        { toFun := fun p => p.1.prod p.2
          map_add' := by intros; ext <;> rfl
          map_smul' := by intros; ext <;> rfl }
      obtain ⟨D,hD,hpair⟩ := (ih X (X →L[ℝ] V) (X →L[ℝ] W) A B hA hB).1
      obtain ⟨C,hC,hpost⟩ := pair_post ih X D hD.le
        (fun p : (X →L[ℝ] V) × (X →L[ℝ] W) => L p) L.toContinuousLinearMap.contDiff
      refine ⟨max (max A B) C,hC.trans_le (le_max_right _ _),?_⟩
      intro f f' g g' x y t ht hf hg
      refine BallPair.of_derivative ht (hf.left.1.prodMk hg.left.1)
        (hf.right.1.prodMk hg.right.1) ?_ ?_ ?_ ?_
      · rw [Prod.norm_def]
        exact max_le_max hf.left.value hg.left.value
      · rw [Prod.norm_def]
        exact max_le_max hf.right.value hg.right.value
      · rw [Prod.dist_eq]
        exact max_le (hf.dist_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ht))
          (hg.dist_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ht))
      have hp := hpair _ _ _ _ x y t ht hf.tail.derivative hg.tail.derivative
      apply (hpost _ _ x y t ht hp).congr
      · filter_upwards [HigherHolder.diff hf.left.1,HigherHolder.diff hg.left.1] with z hz hz'
        exact (hz.hasFDerivAt.prodMk hz'.hasFDerivAt).fderiv
      · filter_upwards [HigherHolder.diff hf.right.1,HigherHolder.diff hg.right.1] with z hz hz'
        exact (hz.hasFDerivAt.prodMk hz'.hasFDerivAt).fderiv
    · let chain : (V →L[ℝ] W) × (X →L[ℝ] V) → (X →L[ℝ] W) :=
        fun p => p.1.comp p.2
      have hchain : ContDiff ℝ (↑(n+1 : ℕ)) chain := by
        unfold chain
        exact contDiff_fst.clm_comp contDiff_snd
      obtain ⟨D,hD,hcomp⟩ := (ih X V (V →L[ℝ] W) A B hA hB).2
      obtain ⟨P,hP,hpair⟩ := (ih X (V →L[ℝ] W) (X →L[ℝ] V) D A hD.le hA).1
      obtain ⟨C,hC,hpost⟩ := pair_post ih X P hP.le chain hchain
      refine ⟨max B C,hC.trans_le (le_max_right _ _),?_⟩
      intro f f' g g' x y t ht hf hg
      refine BallPair.of_derivative ht (hg.left.1.comp x hf.left.1) (hg.right.1.comp y hf.right.1)
        hg.left.value hg.right.value hg.dist_le ?_
      have hd := hcomp f f' _ _ x y t ht hf.lower hg.tail.derivative
      have hp := hpair _ _ _ _ x y t ht hd hf.derivative
      apply (hpost _ _ x y t ht hp).congr
      · filter_upwards [HigherHolder.diff hf.left.1,
          hf.left.1.continuousAt.eventually (HigherHolder.diff hg.left.1)] with z hz hz'
        exact (hz'.hasFDerivAt.comp z hz.hasFDerivAt).fderiv
      · filter_upwards [HigherHolder.diff hf.right.1,
          hf.right.1.continuousAt.eventually (HigherHolder.diff hg.right.1)] with z hz hz'
        exact (hz'.hasFDerivAt.comp z hz.hasFDerivAt).fderiv

theorem compose_pair (n : ℕ) (X V W : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f f' : X → V) (g g' : V → W) (x y : X) (t : ℝ), 0 ≤ t →
      TailPair n A t f x f' y → BallPair n B t g (f x) g' (f' y) →
        BallPair n C t (g ∘ f) x (g' ∘ f') y :=
  (pair_laws n X V W A B hA hB).2

/-- Inversion on uniformly well-conditioned endomorphisms. The spare
derivative used by compact_pair belongs to the fixed inversion operation. -/
theorem reciprocal_pair (d n : ℕ) (L A : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ e e' : E d →L[ℝ] E d, ‖e‖ ≤ L →
      (∀ v, ‖v‖ ≤ L * ‖e v‖) → ‖e'‖ ≤ L → (∀ v, ‖v‖ ≤ L * ‖e' v‖) →
      ∀ t : ℝ, 0 ≤ t → dist e e' ≤ A*t →
      BallPair n C t (Ring.inverse : (E d →L[ℝ] E d) → (E d →L[ℝ] E d)) e Ring.inverse e' := by
  let K := closedBall (0 : E d →L[ℝ] E d) L ∩
    ⋂ v : E d, {e : E d →L[ℝ] E d | ‖v‖ ≤ L * ‖e v‖}
  have hc : IsCompact K := by
    apply (isCompact_closedBall (0 : E d →L[ℝ] E d) L).inter_right
    apply isClosed_iInter
    intro v
    have hu : Continuous (fun e : E d →L[ℝ] E d => e v) :=
      continuous_id.clm_apply continuous_const
    exact isClosed_le continuous_const (continuous_const.mul hu.norm)
  obtain ⟨_,_,hi⟩ := inverse_ball d (n+1) L hL
  obtain ⟨C,hC,h⟩ := compact_pair n hc A Ring.inverse (fun e he =>
    (hi e (by simpa only [mem_closedBall,dist_zero_right] using he.1)
      (fun v => mem_iInter.mp he.2 v)).1)
  refine ⟨C,hC,?_⟩
  intro e e' he he₁ he' he₂
  exact h e ⟨by simpa only [mem_closedBall,dist_zero_right] using he,mem_iInter.mpr he₁⟩
    e' ⟨by simpa only [mem_closedBall,dist_zero_right] using he',mem_iInter.mpr he₂⟩

end RitzPk.Completion.Public.FilteredLift
