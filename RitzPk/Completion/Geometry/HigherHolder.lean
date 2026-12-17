import RitzPk.Completion.Geometry.CompactHolderBound
import RitzPk.Completion.Geometry.HolderImplicit
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open Filter Set Metric
open scoped Topology

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {α : ℝ} {x : X} {f : X → Y}

def HigherHolder (n : ℕ) (α : ℝ) (f : X → Y) (x : X) : Prop :=
  ContDiffAt ℝ n f x ∧ HolderGerm α (iteratedFDeriv ℝ n f) x

namespace HigherHolder

theorem low (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) :
    ContDiffAt ℝ 1 f x := hf.of_le (by exact_mod_cast Nat.succ_pos n)

theorem diff (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((low hf).eventually (fun heq => ENat.one_ne_top (WithTop.coe_injective heq))).mono
    (fun _ h => h.differentiableAt one_ne_zero)

theorem derivative (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) :
    ContDiffAt ℝ n (fderiv ℝ f) x := by
  obtain ⟨g,⟨U,hU,hg⟩,hc⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (f := f) (x := x) (n := n)).mp
      (by simpa using hf)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hU] with y hy
  exact (hg y hy).fderiv

theorem at_zero : HigherHolder 0 α f x ↔ ContDiffAt ℝ 0 f x ∧ HolderGerm α f x := by
  unfold HigherHolder HolderGerm
  simp only [Nat.cast_zero,iteratedFDeriv_zero_eq_comp,Function.comp_apply,
    ← map_sub,LinearIsometryEquiv.norm_map]

theorem step : HigherHolder (n+1) α f x ↔
    ContDiffAt ℝ (↑(n+1 : ℕ)) f x ∧ HigherHolder n α (fderiv ℝ f) x := by
  have he : HolderGerm α (iteratedFDeriv ℝ (n+1) f) x ↔
      HolderGerm α (iteratedFDeriv ℝ n (fderiv ℝ f)) x := by
    unfold HolderGerm
    have hs (y z : X) := (continuousMultilinearCurryRightEquiv' ℝ n X Y).symm.isometry.dist_eq
      (iteratedFDeriv ℝ n (fderiv ℝ f) y) (iteratedFDeriv ℝ n (fderiv ℝ f) z)
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,← dist_eq_norm, hs]
  exact ⟨fun h => ⟨h.1,derivative h.1,he.mp h.2⟩,fun h => ⟨h.1,he.mpr h.2.2⟩⟩

theorem congr {g : X → Y} (hf : HigherHolder n α f x) (h : g =ᶠ[𝓝 x] f) :
    HigherHolder n α g x := by
  exact ⟨hf.1.congr_of_eventuallyEq h,hf.2.congr (Filter.EventuallyEq.iteratedFDeriv ℝ h n)⟩

theorem extra (ha : 0 < α) (hb : α ≤ 1) (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) :
    HigherHolder n α f x := by
  induction n generalizing Y with
  | zero =>
    have hc := low hf
    obtain ⟨L,V,hV,hL⟩ := hc.exists_lipschitzOnWith
    refine at_zero.mpr ⟨hc.of_le (by norm_num),L,L.coe_nonneg,V ∩ ball x (1/2),
      inter_mem hV (ball_mem_nhds x (by norm_num)),?_⟩
    intro y hy z hz
    have hd : dist y z ≤ 1 := by
      have ht := dist_triangle y x z
      rw [dist_comm x z] at ht
      linarith [mem_ball.mp hy.2,mem_ball.mp hz.2]
    have hp : dist y z ≤ dist y z ^ α := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hd ha.le hb
    rw [← dist_eq_norm]
    exact (hL.dist_le_mul y hy.1 z hz.1).trans (mul_le_mul_of_nonneg_left hp L.coe_nonneg)
  | succ n ih =>
    exact step.mpr ⟨hf.of_le (by exact_mod_cast Nat.le_succ (n+1)),ih (derivative hf)⟩

theorem smooth (ha : 0 < α) (hb : α ≤ 1)
    (hf : ContDiffAt ℝ (↑(⊤ : ℕ∞)) f x) : HigherHolder n α f x :=
  extra ha hb (hf.of_le (WithTop.coe_le_coe.mpr (le_top : ((n+1 : ℕ) : ℕ∞) ≤ ⊤)))

private theorem post_zero {g : Y → Z} (hg : ContDiffAt ℝ 1 g (f x))
    (hf : HigherHolder 0 α f x) : HolderGerm α (g ∘ f) x := by
  obtain ⟨L,V,hV,hL⟩ := hg.exists_lipschitzOnWith
  obtain ⟨C,hC,U,hU,h⟩ := (at_zero.mp hf).2
  refine ⟨L*C,by positivity,U ∩ f ⁻¹' V,inter_mem hU (hf.1.continuousAt hV),?_⟩
  intro y hy z hz
  rw [← dist_eq_norm,mul_assoc]
  apply (hL.dist_le_mul _ hy.2 _ hz.2).trans
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (h y hy.1 z hz.1) L.coe_nonneg

/-- All spaces used for the chart calculation and their operator spaces
are finite dimensional. This also gives a simple smooth pairing map. -/
private def Laws (n : ℕ) (α : ℝ) : Prop :=
  ∀ {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {y : U} {u : U → V}, HigherHolder n α u y →
    (∀ {v : U → W}, HigherHolder n α v y → HigherHolder n α (fun z => (u z,v z)) y) ∧
    (∀ {v : V → W}, HigherHolder n α v (u y) →
      ContDiffAt ℝ 1 u y ∨ ContDiffAt ℝ 1 v (u y) → HigherHolder n α (v ∘ u) y)

private theorem laws (ha : 0 < α) (hb : α ≤ 1) (n : ℕ) : Laws n α := by
  induction n with
  | zero =>
    intro U V W _ _ _ _ _ _ _ _ _ y u hu
    constructor
    · intro v hv
      apply at_zero.mpr
      refine ⟨by simpa using hu.1.prodMk hv.1,?_⟩
      refine (at_zero.mp hu).2.combine (at_zero.mp hv).2 zero_le_one zero_le_one
        (univ_mem : (univ : Set U) ∈ 𝓝 y) ?_
      intro a _ b _
      rw [one_mul,one_mul,Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    · intro v hv h
      refine at_zero.mpr ⟨by simpa using hv.1.comp y hu.1,?_⟩
      rcases h with h|h
      · exact (at_zero.mp hv).2.comp_C1 h ha
      · exact post_zero h hu
  | succ n ih =>
    intro U V W _ _ _ _ _ _ _ _ _ y u hu
    have du := (step.mp hu).2
    constructor
    · intro v hv
      refine step.mpr ⟨hu.1.prodMk hv.1,?_⟩
      let A : ((U →L[ℝ] V) × (U →L[ℝ] W)) →ₗ[ℝ] (U →L[ℝ] V × W) :=
        { toFun := fun p => p.1.prod p.2
          map_add' := by intros; ext <;> rfl
          map_smul' := by intros; ext <;> rfl }
      have hA : ContDiff ℝ (↑(n+1 : ℕ)) (fun p => A p) := A.toContinuousLinearMap.contDiff
      have hp := (ih (W := U →L[ℝ] W) du).1 (step.mp hv).2
      apply ((ih (W := U →L[ℝ] V × W) hp).2 (extra ha hb hA.contDiffAt)
        (Or.inr (low hA.contDiffAt))).congr
      filter_upwards [diff hu.1,diff hv.1] with z hz hz'
      exact (hz.hasFDerivAt.prodMk hz'.hasFDerivAt).fderiv
    · intro v hv _
      refine step.mpr ⟨hv.1.comp y hu.1,?_⟩
      have ha' := (ih (W := V →L[ℝ] W) (extra ha hb hu.1)).2
        (step.mp hv).2 (Or.inl (low hu.1))
      have hp := (ih (W := U →L[ℝ] V) ha').1 du
      have hc : ContDiff ℝ (↑(n+1 : ℕ))
          (fun p : (V →L[ℝ] W) × (U →L[ℝ] V) => p.1.comp p.2) :=
        contDiff_fst.clm_comp contDiff_snd
      apply ((ih (W := U →L[ℝ] W) hp).2 (extra ha hb hc.contDiffAt)
        (Or.inr (low hc.contDiffAt))).congr
      filter_upwards [diff hu.1,hu.1.continuousAt.eventually (diff hv.1)] with z hz hz'
      exact (hz'.hasFDerivAt.comp z hz.hasFDerivAt).fderiv

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]

theorem pair {g : X → Z} (hf : HigherHolder n α f x) (hg : HigherHolder n α g x)
    (ha : 0 < α) (hb : α ≤ 1) : HigherHolder n α (fun y => (f y,g y)) x :=
  (laws ha hb n (W := Z) hf).1 hg

theorem pre {g : Y → Z} (hg : HigherHolder n α g (f x))
    (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) (ha : 0 < α) (hb : α ≤ 1) :
    HigherHolder n α (g ∘ f) x :=
  (laws ha hb n (W := Z) (extra ha hb hf)).2 hg (Or.inl (low hf))

theorem post {g : Y → Z} (hf : HigherHolder n α f x)
    (hg : ContDiffAt ℝ (↑(n+1 : ℕ)) g (f x)) (ha : 0 < α) (hb : α ≤ 1) :
    HigherHolder n α (g ∘ f) x :=
  (laws ha hb n (W := Z) hf).2 (extra ha hb hg) (Or.inr (low hg))

end HigherHolder
end RitzPk.Completion.Geometry
