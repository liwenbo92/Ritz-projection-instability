import RitzPk.ClosedV9Jet
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Closed
open Completion.Geometry Set Filter
open scoped Topology NNReal ContDiff
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {α : ℝ} {S : Set X} {f : X → Y}

private def Laws (n : ℕ) (α : ℝ) : Prop :=
  ∀ {U V W : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {K : Set U} {u : U → V}, IsCompact K → Jet n α u K →
    (∀ {v : U → W}, Jet n α v K → Jet n α (fun z => (u z,v z)) K) ∧
    (∀ {v : V → W}, Jet n α v (u '' K) →
      ((∀ x ∈ K, ContDiffAt ℝ 1 u x) ∨ (∀ y ∈ u '' K, ContDiffAt ℝ 1 v y)) →
        Jet n α (v ∘ u) K)

private theorem laws (ha : 0 < α) (hb : α ≤ 1) (n : ℕ) : Laws n α := by
  induction n with
  | zero =>
    intro U V W _ _ _ _ _ _ _ _ _ K u hK hu
    obtain ⟨C,hC,bu⟩ := (zero.mp hu).2
    constructor
    · intro v hv
      obtain ⟨D,hD,bv⟩ := (zero.mp hv).2
      refine zero.mpr ⟨fun x hx => by simpa using (hu.1 x hx).prodMk (hv.1 x hx),
        max C D,le_max_of_le_left hC,?_⟩
      intro x hx y hy
      rw [Prod.norm_def]
      exact max_le ((bu x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
        ((bv x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    · intro v hv h
      refine zero.mpr ⟨fun x hx => by simpa using
        (hv.1 _ (mem_image_of_mem u hx)).comp x (hu.1 x hx),?_⟩
      rcases h with h|h
      · obtain ⟨L,hL⟩ := lip hK h
        obtain ⟨D,hD,bv⟩ := (zero.mp hv).2
        refine ⟨D * (L:ℝ)^α,by positivity,?_⟩
        intro x hx y hy
        apply (bv _ (mem_image_of_mem u hx) _ (mem_image_of_mem u hy)).trans
        rw [mul_assoc,← Real.mul_rpow L.coe_nonneg dist_nonneg]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg
          (hL.dist_le_mul x hx y hy) ha.le) hD
      obtain ⟨L,hL⟩ := lip (hu.image hK) h
      refine ⟨L*C,by positivity,?_⟩
      intro x hx y hy
      rw [← dist_eq_norm,mul_assoc]
      apply (hL.dist_le_mul _ (mem_image_of_mem u hx) _ (mem_image_of_mem u hy)).trans
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (bu x hx y hy) L.coe_nonneg
  | succ n ih =>
    intro U V W _ _ _ _ _ _ _ _ _ K u hK hu
    have du := (step.mp hu).2
    constructor
    · intro v hv
      refine step.mpr ⟨fun x hx => (hu.1 x hx).prodMk (hv.1 x hx),?_⟩
      let A : ((U →L[ℝ] V) × (U →L[ℝ] W)) →ₗ[ℝ] (U →L[ℝ] V × W) :=
        { toFun := fun p => p.1.prod p.2
          map_add' := by intros; ext <;> rfl
          map_smul' := by intros; ext <;> rfl }
      have hA : ContDiff ℝ (↑(n+1 : ℕ)) (fun p => A p) := A.toContinuousLinearMap.contDiff
      have hp := (ih (W := U →L[ℝ] W) hK du).1 (step.mp hv).2
      apply ((ih (W := U →L[ℝ] V × W) hK hp).2
        (extra ha hb (hp.image hK) (fun _ _ => hA.contDiffAt))
        (Or.inr (fun _ _ => HigherHolder.low hA.contDiffAt))).congr
      intro x hx
      filter_upwards [HigherHolder.diff (hu.1 x hx),HigherHolder.diff (hv.1 x hx)] with z hz hz'
      exact (hz.hasFDerivAt.prodMk hz'.hasFDerivAt).fderiv
    · intro v hv _
      have h (x) (hx : x ∈ K) := hv.1 _ (mem_image_of_mem u hx)
      refine step.mpr ⟨fun x hx => (h x hx).comp x (hu.1 x hx),?_⟩
      have ha' := (ih (W := V →L[ℝ] W) hK (extra ha hb hK hu.1)).2
        (step.mp hv).2 (Or.inl (fun x hx => HigherHolder.low (hu.1 x hx)))
      have hp := (ih (W := U →L[ℝ] V) hK ha').1 du
      have hc : ContDiff ℝ (↑(n+1 : ℕ))
          (fun p : (V →L[ℝ] W) × (U →L[ℝ] V) => p.1.comp p.2) :=
        contDiff_fst.clm_comp contDiff_snd
      apply ((ih (W := U →L[ℝ] W) hK hp).2 (extra ha hb (hp.image hK) (fun _ _ => hc.contDiffAt))
        (Or.inr (fun _ _ => HigherHolder.low hc.contDiffAt))).congr
      intro x hx
      filter_upwards [HigherHolder.diff (hu.1 x hx),
        (hu.1 x hx).continuousAt.eventually (HigherHolder.diff (h x hx))] with z hz hz'
      exact (hz'.hasFDerivAt.comp z hz.hasFDerivAt).fderiv

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z]

theorem Jet.pair {g : X → Z} (hf : Jet n α f S) (hg : Jet n α g S)
    (ha : 0 < α) (hb : α ≤ 1) (hc : IsCompact S) : Jet n α (fun y => (f y,g y)) S :=
  (laws ha hb n (W := Z) hc hf).1 hg

theorem Jet.pre {g : Y → Z} (hg : Jet n α g (f '' S))
    (hf : ∀ x ∈ S, ContDiffAt ℝ (↑(n+1 : ℕ)) f x) (ha : 0 < α) (hb : α ≤ 1) (hc : IsCompact S) :
    Jet n α (g ∘ f) S :=
  (laws ha hb n (W := Z) hc (extra ha hb hc hf)).2 hg (Or.inl fun x hx => HigherHolder.low (hf x hx))

theorem Jet.post {g : Y → Z} (hf : Jet n α f S)
    (hg : ∀ y ∈ f '' S, ContDiffAt ℝ (↑(n+1 : ℕ)) g y) (ha : 0 < α) (hb : α ≤ 1) (hc : IsCompact S) :
    Jet n α (g ∘ f) S :=
  (laws ha hb n (W := Z) hc hf).2 (extra ha hb (hf.image hc) hg)
    (Or.inr fun y hy => HigherHolder.low (hg y hy))
end RitzPk.FitV9.Closed
end
