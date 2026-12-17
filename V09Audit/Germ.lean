import RitzPk.Completion.Geometry.HigherImplicit
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.V09Audit

open Filter Set Metric RitzPk.Completion.Geometry RitzMain.Analysis.Sobolev
open scoped Topology

structure Gauge where
  ω : ℝ → ℝ
  mono : MonotoneOn ω (Ici 0)
  lower : ∀ t, 0 ≤ t → t ≤ ω t

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {α : Gauge} {x : X} {f : X → Y}

def ModGerm (α : Gauge) (f : X → Y) (x : X) : Prop :=
  ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
    ‖f y - f z‖ ≤ C * α.ω (D * dist y z)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
theorem ModGerm.congr {g : X → Y} (hf : ModGerm α f x) (h : g =ᶠ[𝓝 x] f) :
    ModGerm α g x := by
  obtain ⟨C,D,hC,hD,U,hU,hf'⟩ := hf
  refine ⟨C,D,hC,hD,U ∩ {x | g x = f x},inter_mem hU h,?_⟩
  intro y hy z hz
  rw [show g y = f y from hy.2,show g z = f z from hz.2]
  exact hf' y hy.1 z hz.1

theorem inc (α : Gauge) {C D A B t : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (ht : 0 ≤ t) (ha : C ≤ A) (hb : D ≤ B) :
    C * α.ω (D*t) ≤ A * α.ω (B*t) := by
  have h := mul_nonneg hd ht
  exact mul_le_mul ha (α.mono h (mul_nonneg (hd.trans hb) ht) (mul_le_mul_of_nonneg_right hb ht))
    (h.trans (α.lower _ h)) (hc.trans ha)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
theorem ModGerm.pair {g : X → Z} (hf : ModGerm α f x) (hg : ModGerm α g x) :
    ModGerm α (fun y => (f y,g y)) x := by
  obtain ⟨C,D,hC,hD,U,hU,h⟩ := hf
  obtain ⟨A,B,hA,hB,V,hV,k⟩ := hg
  refine ⟨max C A,max D B,hC.trans (le_max_left _ _),hD.trans (le_max_left _ _),
    U ∩ V,inter_mem hU hV,?_⟩
  intro y hy z hz
  rw [Prod.norm_def]
  exact max_le ((h y hy.1 z hz.1).trans (inc α hC hD dist_nonneg (le_max_left _ _) (le_max_left _ _)))
    ((k y hy.2 z hz.2).trans (inc α hA hB dist_nonneg (le_max_right _ _) (le_max_right _ _)))

omit [NormedSpace ℝ Z] in
theorem ModGerm.pre {g : Y → Z} (hg : ModGerm α g (f x)) (hf : ContDiffAt ℝ 1 f x) :
    ModGerm α (g ∘ f) x := by
  obtain ⟨L,V,hV,hL⟩ := hf.exists_lipschitzOnWith
  obtain ⟨C,D,hC,hD,U,hU,h⟩ := hg
  refine ⟨C,D*L,hC,by positivity,V ∩ f ⁻¹' U,inter_mem hV (hf.continuousAt hU),?_⟩
  intro y hy z hz
  apply (h _ hy.2 _ hz.2).trans
  rw [mul_assoc D]
  exact mul_le_mul_of_nonneg_left (α.mono (mul_nonneg hD dist_nonneg)
    (mul_nonneg hD (mul_nonneg L.coe_nonneg dist_nonneg))
    (mul_le_mul_of_nonneg_left (hL.dist_le_mul _ hy.1 _ hz.1) hD)) hC

def Jet (n : ℕ) (α : Gauge) (f : X → Y) (x : X) : Prop :=
  ContDiffAt ℝ n f x ∧ ModGerm α (iteratedFDeriv ℝ n f) x

end RitzPk.V09Audit
namespace RitzPk.V09Audit.Jet
open Filter Set Metric RitzPk.Completion.Geometry RitzMain.Analysis.Sobolev
open scoped Topology

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {α : Gauge} {x : X} {f : X → Y}

open HigherHolder

theorem at_zero : Jet 0 α f x ↔ ContDiffAt ℝ 0 f x ∧ ModGerm α f x := by
  unfold Jet ModGerm
  simp only [Nat.cast_zero,iteratedFDeriv_zero_eq_comp,Function.comp_apply,
    ← map_sub,LinearIsometryEquiv.norm_map]

theorem step : Jet (n+1) α f x ↔
    ContDiffAt ℝ (↑(n+1 : ℕ)) f x ∧ Jet n α (fderiv ℝ f) x := by
  have he : ModGerm α (iteratedFDeriv ℝ (n+1) f) x ↔
      ModGerm α (iteratedFDeriv ℝ n (fderiv ℝ f)) x := by
    unfold ModGerm
    have hs (y z : X) := (continuousMultilinearCurryRightEquiv' ℝ n X Y).symm.isometry.dist_eq
      (iteratedFDeriv ℝ n (fderiv ℝ f) y) (iteratedFDeriv ℝ n (fderiv ℝ f) z)
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,← dist_eq_norm, hs]
  exact ⟨fun h => ⟨h.1,derivative h.1,he.mp h.2⟩,fun h => ⟨h.1,he.mpr h.2.2⟩⟩

theorem congr {g : X → Y} (hf : Jet n α f x) (h : g =ᶠ[𝓝 x] f) :
    Jet n α g x := by
  exact ⟨hf.1.congr_of_eventuallyEq h,hf.2.congr (Filter.EventuallyEq.iteratedFDeriv ℝ h n)⟩

theorem extra (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) :
    Jet n α f x := by
  induction n generalizing Y with
  | zero =>
    have hc := low hf
    obtain ⟨L,V,hV,hL⟩ := hc.exists_lipschitzOnWith
    refine at_zero.mpr ⟨hc.of_le (by norm_num),L,1,L.coe_nonneg,zero_le_one,V,hV,?_⟩
    intro y hy z hz
    rw [← dist_eq_norm,one_mul]
    exact (hL.dist_le_mul y hy z hz).trans
      (mul_le_mul_of_nonneg_left (α.lower _ dist_nonneg) L.coe_nonneg)
  | succ n ih =>
    exact step.mpr ⟨hf.of_le (by exact_mod_cast Nat.le_succ (n+1)),ih (derivative hf)⟩

theorem smooth
    (hf : ContDiffAt ℝ (↑(⊤ : ℕ∞)) f x) : Jet n α f x :=
  extra (hf.of_le (WithTop.coe_le_coe.mpr (le_top : ((n+1 : ℕ) : ℕ∞) ≤ ⊤)))

private theorem post_zero {g : Y → Z} (hg : ContDiffAt ℝ 1 g (f x))
    (hf : Jet 0 α f x) : ModGerm α (g ∘ f) x := by
  obtain ⟨L,V,hV,hL⟩ := hg.exists_lipschitzOnWith
  obtain ⟨C,D,hC,hD,U,hU,h⟩ := (at_zero.mp hf).2
  refine ⟨L*C,D,by positivity,hD,U ∩ f ⁻¹' V,inter_mem hU (hf.1.continuousAt hV),?_⟩
  intro y hy z hz
  rw [← dist_eq_norm,mul_assoc]
  apply (hL.dist_le_mul _ hy.2 _ hz.2).trans
  rw [dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (h y hy.1 z hz.1) L.coe_nonneg

/-- All spaces used for the chart calculation and their operator spaces
are finite dimensional. This also gives a simple smooth pairing map. -/
private def Laws (n : ℕ) (α : Gauge) : Prop :=
  ∀ {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {y : U} {u : U → V}, Jet n α u y →
    (∀ {v : U → W}, Jet n α v y → Jet n α (fun z => (u z,v z)) y) ∧
    (∀ {v : V → W}, Jet n α v (u y) →
      ContDiffAt ℝ 1 u y ∨ ContDiffAt ℝ 1 v (u y) → Jet n α (v ∘ u) y)

private theorem laws (n : ℕ) : Laws n α := by
  induction n with
  | zero =>
    intro U V W _ _ _ _ _ _ _ _ _ y u hu
    constructor
    · intro v hv
      apply at_zero.mpr
      refine ⟨by simpa using hu.1.prodMk hv.1,?_⟩
      exact (at_zero.mp hu).2.pair (at_zero.mp hv).2
    · intro v hv h
      refine at_zero.mpr ⟨by simpa using hv.1.comp y hu.1,?_⟩
      rcases h with h|h
      · exact (at_zero.mp hv).2.pre h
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
      apply ((ih (W := U →L[ℝ] V × W) hp).2 (extra hA.contDiffAt)
        (Or.inr (low hA.contDiffAt))).congr
      filter_upwards [diff hu.1,diff hv.1] with z hz hz'
      exact (hz.hasFDerivAt.prodMk hz'.hasFDerivAt).fderiv
    · intro v hv _
      refine step.mpr ⟨hv.1.comp y hu.1,?_⟩
      have ha' := (ih (W := V →L[ℝ] W) (extra hu.1)).2
        (step.mp hv).2 (Or.inl (low hu.1))
      have hp := (ih (W := U →L[ℝ] V) ha').1 du
      have hc : ContDiff ℝ (↑(n+1 : ℕ))
          (fun p : (V →L[ℝ] W) × (U →L[ℝ] V) => p.1.comp p.2) :=
        contDiff_fst.clm_comp contDiff_snd
      apply ((ih (W := U →L[ℝ] W) hp).2 (extra hc.contDiffAt)
        (Or.inr (low hc.contDiffAt))).congr
      filter_upwards [diff hu.1,hu.1.continuousAt.eventually (diff hv.1)] with z hz hz'
      exact (hz'.hasFDerivAt.comp z hz.hasFDerivAt).fderiv

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]

theorem pair {g : X → Z} (hf : Jet n α f x) (hg : Jet n α g x)
     : Jet n α (fun y => (f y,g y)) x :=
  (laws (α := α) n (W := Z) hf).1 hg

theorem pre {g : Y → Z} (hg : Jet n α g (f x))
    (hf : ContDiffAt ℝ (↑(n+1 : ℕ)) f x)  :
    Jet n α (g ∘ f) x :=
  (laws (α := α) n (W := Z) (extra hf)).2 hg (Or.inl (low hf))

theorem post {g : Y → Z} (hf : Jet n α f x)
    (hg : ContDiffAt ℝ (↑(n+1 : ℕ)) g (f x))  :
    Jet n α (g ∘ f) x :=
  (laws (α := α) n (W := Z) hf).2 (extra hg) (Or.inr (low hg))

end RitzPk.V09Audit.Jet

end
