import RitzPk.IntrinsicComponents

/-!
# Error bounds after flattening the exceptional balls
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

open ShrinkingBalls Geometry.ShrinkingBalls
variable {N : ℕ}

theorem mixed_value_error_le (R : Frame Ω) (f g : E d → ℝ)
    {L : ℝ≥0} (hg : LipschitzWith L g) {V H : ℝ} (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hvalue : ∀ x, ‖g x-f x‖ ≤ V) (hdiam : ∀ i, diam (R.mesh.T i).cell ≤ H)
    (K : Set (E d)) (hKΩ : K ⊆ (Ω : Set (E d))) (hfK : tsupport f ⊆ K)
    (hstar : ∀ (i : Fin R.mesh.n) (a : Fin (d+1)),
      g (physicalVertex R.mesh i a)≠0 → (R.mesh.T i).cell ⊆ K) :
    ∀ x, ENNReal.ofReal (‖CompatibleNodal.interpolant R.mesh g x-f x‖^2) ≤
      K.indicator (fun _ => ENNReal.ofReal (((L : ℝ)*H+V)^2)) x := by
  intro x
  by_cases hxK : x ∈ K
  · rw [Set.indicator_of_mem hxK]
    have hxClosure := subset_closure (hKΩ hxK)
    rw [R.mesh.cover] at hxClosure
    obtain ⟨i,hi,hp⟩ := chosen_piece R.mesh g hxClosure
    have hval : ‖CompatibleNodal.interpolant R.mesh g x-f x‖ ≤ (L : ℝ)*H+V := by
      calc
        _ = ‖(CompatibleNodal.interpolant R.mesh g x-g x)+(g x-f x)‖ := by congr 1; ring
        _ ≤ ‖CompatibleNodal.interpolant R.mesh g x-g x‖+‖g x-f x‖ := norm_add_le _ _
        _ ≤ (L : ℝ)*H+V := add_le_add (by
          rw [hp]
          exact (piece_value_error R.mesh i hg hi).trans
            (mul_le_mul_of_nonneg_left (hdiam i) L.coe_nonneg)) (hvalue x)
    exact ENNReal.ofReal_le_ofReal
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hval)
  · have hI := IntrinsicApproximation.interpolant_zero_outside R g K hstar hxK
    have hf₀ := image_eq_zero_of_notMem_tsupport (fun h => hxK (hfK h))
    simp only [hI,Pi.zero_apply,hf₀,sub_self,norm_zero,zero_pow (by decide : 2≠0),
      ENNReal.ofReal_zero,Set.indicator_of_notMem hxK,le_refl]

/-- The full actual gradient estimate after flattening. The input
`hbad` is only a whole-cell geometric containment in the explicitly
merged inner balls; the zero gradient is derived here from it. -/
theorem flattened_gradient_error_le (R : Frame Ω)
    (s : Finset (Fin N)) (c : Fin N → E d) (r : Fin N → ℝ)
    (hr : ∀ a ∈ s, 0 < r a) (hsep : DoubledSeparated s c r)
    {A H : ℝ} (hA : 0 ≤ A) (hH : 0 ≤ H) (hrA : ∀ a ∈ s, r a ≤ A)
    {f : E d → ℝ} {B C Γ L : ℝ≥0} (hf : LipschitzWith B f)
    (hfD : Differentiable ℝ f) (hC : LipschitzWith C (fderiv ℝ f))
    (hshape : R.mesh.ShapeBound Γ) (hg : LipschitzWith L (flatten s c r f))
    (hdiam : ∀ i, diam (R.mesh.T i).cell ≤ H)
    (K : Set (E d)) (hK : IsCompact K) (hKΩ : K ⊆ (Ω : Set (E d)))
    (hfK : tsupport f ⊆ K)
    (hstar : ∀ (i : Fin R.mesh.n) (a : Fin (d+1)),
      flatten s c r f (physicalVertex R.mesh i a)≠0 → (R.mesh.T i).cell ⊆ K)
    (hbad : ∀ i, ¬ R.mesh.WholeMapAffine i → ((R.mesh.T i).cell∩K).Nonempty →
      ∃ a ∈ s, (R.mesh.T i).cell ⊆ closedBall (c a) (r a)) :
    ∀ᵐ x ∂volume,
      ENNReal.ofReal (‖gradient (CompatibleNodal.interpolant R.mesh (flatten s c r f)) x-
        gradient f x‖^2) ≤
      K.indicator (fun _ => ENNReal.ofReal
        ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H)^2)) x+
      (ShrinkingBalls.influenceRegion s c A H).indicator (fun _ => ENNReal.ofReal
        ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(L : ℝ)+(B : ℝ))^2)) x := by
  let g := flatten s c r f
  have hgood : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → R.mesh.WholeMapAffine i →
        ‖gradient (CompatibleNodal.interpolant R.mesh g) x‖ ≤
          ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(L : ℝ) := by
    intro i
    by_cases ha : R.mesh.WholeMapAffine i
    · exact ((ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
        (IntrinsicApproximation.ae_affine_gradient_norm R i ha hshape hg)).mono (fun _ hx hcell _ => hx hcell)
    · exact Eventually.of_forall (fun _ _ h => (ha h).elim)
  have htaylor : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → R.mesh.WholeMapAffine i →
        ‖gradient (CompatibleNodal.interpolant R.mesh f) x-gradient f x‖ ≤
          ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H := by
    intro i
    by_cases ha : R.mesh.WholeMapAffine i
    · exact ((ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
        (affine_error R i ha hshape hfD hC (hdiam i))).mono (fun _ hx hcell _ => hx hcell)
    · exact Eventually.of_forall (fun _ _ h => (ha h).elim)
  have hzero : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → x∈K → ¬ R.mesh.WholeMapAffine i →
        gradient (CompatibleNodal.interpolant R.mesh g) x=0 := by
    intro i
    by_cases ha : R.mesh.WholeMapAffine i
    · exact Eventually.of_forall (fun _ _ _ h => (h ha).elim)
    · by_cases hmeet : ((R.mesh.T i).cell∩K).Nonempty
      · obtain ⟨a,has,hcell⟩ := hbad i ha hmeet
        have hc : EqOn g (fun _ => f (c a)) (R.mesh.T i).cell :=
          (flatten_on_inner_ball s c r hr hsep f has).mono hcell
        exact ((ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp
          (gradient_zero R g i (f (c a)) (fun v => hc (physicalVertex_mem _ _ v)))).mono (fun _ hx hcell _ _ => hx hcell)
      · exact Eventually.of_forall (fun x hx hxK _ => (hmeet ⟨x,hx,hxK⟩).elim)
  have hinterior : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → x∈interior (R.mesh.T i).cell := fun i =>
    (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp (IntrinsicApproximation.ae_cell_interior R i)
  have hfgrad (x : E d) : ‖gradient f x‖ ≤ (B : ℝ) := by
    simpa only [gradient,LinearIsometryEquiv.norm_map] using norm_fderiv_le_of_lipschitz ℝ hf
  filter_upwards [ae_all_iff.mpr hgood,ae_all_iff.mpr htaylor,
    ae_all_iff.mpr hzero,ae_all_iff.mpr hinterior] with x hxgood hxtaylor hxzero hxint
  by_cases hxK : x∈K
  · have hxClosure := subset_closure (hKΩ hxK)
    rw [R.mesh.cover] at hxClosure
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxClosure
    by_cases ha : R.mesh.WholeMapAffine i
    · by_cases hxU : x∈ShrinkingBalls.influenceRegion s c A H
      · have hnorm : ‖gradient (CompatibleNodal.interpolant R.mesh g) x-gradient f x‖ ≤
            ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(L : ℝ)+(B : ℝ) :=
          (norm_sub_le _ _).trans (add_le_add (hxgood i hi ha) (hfgrad x))
        rw [Set.indicator_of_mem hxU]
        exact (ENNReal.ofReal_le_ofReal
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm)).trans
            (le_add_of_nonneg_left bot_le)
      · have he := flatten_eqOn_cell_of_not_influence R.mesh i s c r hr hrA
          (hdiam i) f hi hxU
        have hloc : CompatibleNodal.interpolant R.mesh g =ᶠ[𝓝 x]
            CompatibleNodal.interpolant R.mesh f :=
          interior_nodes R i g f (fun a => he (physicalVertex_mem _ _ a)) (hxint i hi)
        have hgrad : gradient (CompatibleNodal.interpolant R.mesh g) x=
            gradient (CompatibleNodal.interpolant R.mesh f) x := by
          simp only [gradient,hloc.fderiv_eq]
        have hnorm := hxtaylor i hi ha
        rw [Set.indicator_of_mem hxK]
        apply (show ENNReal.ofReal (‖gradient (CompatibleNodal.interpolant R.mesh g) x-
          gradient f x‖^2) ≤ ENNReal.ofReal
            ((((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(C : ℝ)*H)^2) from ?_).trans
              (le_add_of_nonneg_right bot_le)
        rw [hgrad]
        exact ENNReal.ofReal_le_ofReal
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm)
    · obtain ⟨a,has,hcell⟩ := hbad i ha ⟨x,hi,hxK⟩
      have hxU := inner_ball_subset_influenceRegion s c r hA hH hrA has (hcell hi)
      have hnorm : ‖gradient (CompatibleNodal.interpolant R.mesh g) x-gradient f x‖ ≤
          ((d+1 : ℕ) : ℝ)*(Γ : ℝ)*(L : ℝ)+(B : ℝ) := by
        rw [hxzero i hi hxK ha,zero_sub,norm_neg]
        exact (hfgrad x).trans (le_add_of_nonneg_left (by positivity))
      rw [Set.indicator_of_mem hxU]
      exact (ENNReal.ofReal_le_ofReal
        ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm)).trans
          (le_add_of_nonneg_left bot_le)
  · have hs := IntrinsicApproximation.interpolant_tsupport_subset R g K hstar hK.isClosed
    have hI₀ : gradient (CompatibleNodal.interpolant R.mesh g) x=0 := by
      simp only [gradient,fderiv_of_notMem_tsupport ℝ (fun h => hxK (hs h)),map_zero]
    have hf₀ : gradient f x=0 := by
      simp only [gradient,fderiv_of_notMem_tsupport ℝ (fun h => hxK (hfK h)),map_zero]
    rw [hI₀, hf₀, sub_self, norm_zero, zero_pow (by decide : 2≠0), ENNReal.ofReal_zero]
    exact bot_le

end RitzPk.Completion.IntrinsicApproximation
