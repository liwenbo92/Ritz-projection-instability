import RitzPk.Completion.Public.LipschitzR65Stack
import RitzPk.Completion.Geometry.PrismLipCover

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzPk.Completion.Geometry Set Metric
open scoped Classical Topology NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {K J a b : ℝ} {u v : E d → ℝ}

def Rise (K J : ℝ) (f : ℝ → ℝ) (s t : ℝ) : Prop :=
  t-s ≤ K*(f t-f s) ∧ f t-f s ≤ J*(t-s)

theorem Rise.enlarge {f : ℝ → ℝ} {s t C : ℝ} (h : Rise K J f s t)
    (hk : 0 < K) (hst : s ≤ t) (hkC : K ≤ C) (hjC : J ≤ C) : Rise C C f s t := by
  have hf : 0 ≤ f t-f s := by
    apply le_of_mul_le_mul_left _ hk
    rw [mul_zero]
    exact (sub_nonneg.mpr hst).trans h.1
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hkC hf),
    h.2.trans (mul_le_mul_of_nonneg_right hjC (sub_nonneg.mpr hst))⟩

theorem rise_cover {ι : Type*} [Finite ι] (cells : ι → Set ℝ) (f : ℝ → ℝ)
    (hk : 1 ≤ K) (hc : ∀ i, IsClosed (cells i)) (hcov : Icc a b ⊆ ⋃ i, cells i)
    (hl : ∀ i, ∀ s ∈ cells i, ∀ t ∈ cells i, s ≤ t → Rise K K f s t) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → Rise K K f s t := by
  have hp := zero_lt_one.trans_le hk
  have hlip (g : ℝ → ℝ) (B : ℝ) (hb : 0 ≤ B)
      (h : ∀ i, ∀ s ∈ cells i, ∀ t ∈ cells i, s ≤ t → |g t-g s| ≤ B*(t-s)) :
      LipschitzOnWith ⟨B,hb⟩ g (Icc a b) := by
    refine Prism.lipschitzOnWith_of_convex_closed_cover cells g (convex_Icc a b) hc hcov ?_
    intro i
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    rcases le_total s t with hst|hts
    · rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)]
      exact h i s hs t ht hst
    rw [dist_comm,dist_comm t s,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h i t ht s hs hts
  have hu := hlip f K hp.le (by
    intro i s hs t ht hst
    obtain ⟨l,r⟩ := hl i s hs t ht hst
    have hpos : 0 ≤ f t-f s := by
      apply le_of_mul_le_mul_left _ hp
      rw [mul_zero]
      exact (sub_nonneg.mpr hst).trans l
    rw [abs_of_nonneg hpos]
    exact r)
  have hnon : 0 ≤ K-1/K := sub_nonneg.mpr ((div_le_self zero_le_one hk).trans hk)
  let g := fun t => K*t-f t
  have hd := hlip g (K-1/K) hnon (by
    intro i s hs t ht hst
    obtain ⟨l,r⟩ := hl i s hs t ht hst
    have hlo : 1/K*(t-s) ≤ f t-f s := by
      rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hp,mul_comm (f t-f s)]
      exact l
    dsimp only [g]
    rw [abs_of_nonneg (by linarith only [r] : 0 ≤ K*t-f t-(K*s-f s))]
    linarith only [hlo])
  intro s hs t ht hst
  have h₁ := hd.dist_le_mul t ht s hs
  have h₂ := hu.dist_le_mul t ht s hs
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst)] at h₁ h₂
  refine ⟨?_,(le_abs_self _).trans h₂⟩
  have h : K*t-f t-(K*s-f s) ≤ (K-1/K)*(t-s) := (le_abs_self _).trans h₁
  rw [mul_comm K,← div_le_iff₀ hp,show (t-s)/K = 1/K*(t-s) by
    rw [div_mul_eq_mul_div,one_mul]]
  linarith only [h]

/-- The same constant applies to every subdivision and to every
number of sheets, including a body made up of many ordinary layers. -/
theorem band_selection (P : FixedFlowHeight Ω) {K J : ℝ} (hk : 0 < K) (hj : 0 < J) :
    ∃ C : ℝ, 0 < C ∧ (P.heightLip : ℝ) ≤ C ∧
    ∀ {n : ℕ} {a b : ℝ} {u v : E d → ℝ} (f : E d → ℝ → ℝ)
      (S : Fin n → Set (E d × ℝ)), a ≤ b →
      (∀ i, IsClosed (S i)) →
      frontier (P.proxy : Set (E d)) ×ˢ Icc a b ⊆ ⋃ i, S i →
      (∀ p ∈ frontier (P.proxy : Set (E d)), f p a = u p) →
      (∀ p ∈ frontier (P.proxy : Set (E d)), f p b = v p) →
      (∀ p ∈ frontier (P.proxy : Set (E d)), 0 ≤ u p ∧ v p ≤ P.upper) →
      (∀ i p s t, (p,s) ∈ S i → (p,t) ∈ S i → s ≤ t → Rise K J (f p) s t) →
      (∀ i p q t, (p,t) ∈ S i → (q,t) ∈ S i → dist (f p t) (f q t) ≤ J * dist p q) →
      ∃ H : Band P u v a b C, H.value = f := by
  have hb : 0 < P.upper := P.lower_pos.trans_le P.lower_upper
  obtain ⟨D,hD⟩ := SurfaceChart.uniform_selection
    (oneSided_lipschitz_of_C1 (P.proxySmooth 1))
    (P.proxyBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    ⟨J,hj.le⟩ ⟨P.upper,hb.le⟩
  let C := max (max 1 K) (max J (max (D:ℝ) (P.heightLip:ℝ)))
  have hc : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hkc : K ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hjc : J ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hdc : (D:ℝ) ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hpc := zero_lt_one.trans_le hc
  refine ⟨C,hpc,(le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),?_⟩
  intro n a b u v f S hab hclosed hcover hleft hright hrange hv hh
  have vert (p) (hp : p ∈ frontier (P.proxy : Set (E d))) :
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → Rise C C (f p) s t := by
    refine rise_cover (fun i => (fun t => (p,t)) ⁻¹' S i) (f p) hc
      (fun i => (hclosed i).preimage (continuous_const.prodMk continuous_id)) ?_ ?_
    · intro t ht
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (show (p,t) ∈ _ from ⟨hp,ht⟩))
      exact mem_iUnion.mpr ⟨i,hi⟩
    · intro i s hs t ht hst
      exact (hv i p s t hs ht hst).enlarge hk hst hkc hjc
  refine ⟨⟨f,hleft,hright,vert,?_⟩,rfl⟩
  intro p hp q hq t ht
  let T (i : Fin n) := (fun p => (p,t)) ⁻¹' S i
  let g := fun p => f p t
  have cov : frontier (P.proxy : Set (E d)) ⊆ ⋃ i, T i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (show (x,t) ∈ _ from ⟨hx,ht⟩))
    exact mem_iUnion.mpr ⟨i,hi⟩
  have lip (i) : LipschitzOnWith ⟨J,hj.le⟩ g (T i) :=
    LipschitzOnWith.of_dist_le_mul (fun x hx y hy => hh i x y t hx hy)
  have cont : ContinuousOn g (frontier (P.proxy : Set (E d))) :=
    ((locallyFinite_of_finite T).continuousOn_iUnion
      (fun i => (hclosed i).preimage (continuous_id.prodMk continuous_const))
      (fun i => (lip i).continuousOn)).mono cov
  choose w hw he using fun i => (lip i).extend_real
  have bound (x) (hx : x ∈ frontier (P.proxy : Set (E d))) : ‖g x‖ ≤ P.upper := by
    have mono (s) (hs : s ∈ Icc a b) (r) (hr : r ∈ Icc a b) (hsr : s ≤ r) :
        f x s ≤ f x r := by
      apply sub_nonneg.mp
      apply le_of_mul_le_mul_left _ hpc
      rw [mul_zero]
      exact (sub_nonneg.mpr hsr).trans (vert x hx s hs r hr hsr).1
    have h₁ : 0 ≤ g x := (hrange x hx).1.trans ((hleft x hx).symm.trans_le
      (mono a (left_mem_Icc.mpr hab) t ht ht.1))
    rw [Real.norm_eq_abs,abs_of_nonneg h₁]
    exact (mono t ht b (right_mem_Icc.mpr hab) ht.2).trans
      ((hright x hx).trans_le (hrange x hx).2)
  have sel (x) (hx : x ∈ frontier (P.proxy : Set (E d))) : ∃ i, g x = w i x := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hx)
    exact ⟨i,he i hi⟩
  exact ((hD n g w cont bound hw sel).dist_le_mul p hp q hq).trans
    (mul_le_mul_of_nonneg_right hdc dist_nonneg)

end RitzPk.Completion.Public.Annular
