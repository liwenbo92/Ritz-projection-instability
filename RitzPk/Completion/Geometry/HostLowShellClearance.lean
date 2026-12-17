import RitzPk.Completion.Geometry.HostLowShellAffineBounds
import RitzPk.Completion.Geometry.HostContractedChart

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar Set Metric
open scoped Classical Pointwise

variable {d : ℕ}

/-- Affine basis transport uses actual injective affine images. -/
def lowShellAffineBasis (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (e : E d ≃ᵃ[ℝ] E d) : AffineBasis (Fin (d+1)) ℝ (E d) :=
  let hi := b.ind.map' e.toAffineMap e.injective
  ⟨e ∘ b,hi,hi.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E])⟩

@[simp] theorem lowShellAffineBasis_apply (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (e : E d ≃ᵃ[ℝ] E d) (i : Fin (d+1)) : lowShellAffineBasis b e i=e (b i) := rfl

theorem lowShellAffineBasis_hull (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (e : E d ≃ᵃ[ℝ] E d) :
    affineBasisHull (lowShellAffineBasis b e)=e '' affineBasisHull b := by
  erw [affineBasisHull,affineBasisHull,e.toAffineMap.image_convexHull,← Set.range_comp]
  rfl

theorem lowShell_innerHomothety_symm (q x : E d) {δ : ℝ} (hδ : 0<δ) :
    (innerHomothety q δ hδ).symm x=q+δ⁻¹ • (x-q) := by
  apply (innerHomothety q δ hδ).injective
  rw [AffineEquiv.apply_symm_apply,innerHomothety_apply,add_sub_cancel_left,
    smul_smul,mul_inv_cancel₀ hδ.ne',one_smul]
  abel

/-- The explicit contraction stays close enough to the identity to
retain a common half-clearance ball about every admissible point. -/
theorem exists_lowShell_fixedInnerHost
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (q : E d)
    (hq : q∈interior (affineBasisHull b)) (r : ℝ) (hr : 0<r) :
    ∃ (δ : ℝ) (hδ : 0<δ), δ<1 ∧
      innerHomothety q δ hδ '' affineBasisHull b⊆interior (affineBasisHull b) ∧
      ∀ p : E d, closedBall p r⊆interior (affineBasisHull b) →
        closedBall p (r/2)⊆interior
          (affineBasisHull (lowShellAffineBasis b (innerHomothety q δ hδ))) := by
  let D : ℝ := diam (affineBasisHull b)
  have hD : 0≤D := diam_nonneg
  let t : ℝ := r/(2*(D+1))
  have ht : 0<t := div_pos hr (by positivity)
  let δ : ℝ := (1+t)⁻¹
  have hδ : 0<δ := inv_pos.mpr (by linarith)
  have hδ1 : δ<1 := by
    unfold δ
    rw [← one_div]
    apply (div_lt_iff₀ (by linarith : 0<1+t)).mpr
    linarith
  have hδinv : δ⁻¹-1=t := by dsimp only [δ]; rw [inv_inv]; ring
  have hbudget : t*D≤r/2 := by
    dsimp only [t]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<2*(D+1))).mpr
    nlinarith
  refine ⟨δ,hδ,hδ1,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hcombo := (convex_convexHull ℝ (range b)).combo_interior_self_mem_interior
      hq hx (sub_pos.mpr hδ1) hδ.le (sub_add_cancel 1 δ)
    simpa only [innerHomothety,RitzMain.Geometry.SmoothCut.cutPhysicalSimilarity_apply] using! hcombo
  · intro p hclear x hx
    let e := innerHomothety q δ hδ
    have hxK : x∈affineBasisHull b :=
      interior_subset (hclear ((closedBall_subset_closedBall (by linarith : r/2≤r)) hx))
    have hdist : ‖x-q‖≤D := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem (affineBasisHull_isCompact b).isBounded hxK (interior_subset hq)
    have hmove : dist (e.symm x) x≤r/2 := by
      have heq : e.symm x-x=(δ⁻¹-1) • (x-q) := by
        rw [lowShell_innerHomothety_symm]
        simp only [sub_smul,one_smul]
        abel
      rw [dist_eq_norm,heq,hδinv,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      exact (mul_le_mul_of_nonneg_left hdist ht.le).trans hbudget
    have hpre : e.symm x∈interior (affineBasisHull b) := by
      apply hclear
      have htriangle := dist_triangle (e.symm x) x p
      change dist x p≤r/2 at hx
      change dist (e.symm x) p≤r
      linarith
    erw [lowShellAffineBasis_hull,← e.toHomeomorphOfFiniteDimensional.image_interior]
    exact ⟨e.symm x,hpre,e.apply_symm_apply x⟩

theorem lowShell_contraction_lipschitz (q : E d) {δ : ℝ} (hδ : 0<δ) :
    let D : ℝ := δ+δ⁻¹+1
    LipschitzWith ⟨D,by positivity⟩ (innerHomothety q δ hδ) ∧
      LipschitzWith ⟨D,by positivity⟩ (innerHomothety q δ hδ).symm := by
  let D : ℝ := δ+δ⁻¹+1
  have hDδ : δ≤D := by dsimp only [D]; linarith [inv_pos.mpr hδ]
  have hDi : δ⁻¹≤D := by dsimp only [D]; linarith
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [innerHomothety_dist]
    exact mul_le_mul_of_nonneg_right hDδ dist_nonneg
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    let e := innerHomothety q δ hδ
    have hdist := innerHomothety_dist q δ hδ (e.symm x) (e.symm y)
    rw [e.apply_symm_apply,e.apply_symm_apply] at hdist
    have heq : dist (e.symm x) (e.symm y)=δ⁻¹*dist x y := by
      rw [hdist]
      field_simp [hδ.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_right hDi dist_nonneg

end RitzPk.Completion.Geometry.Host
