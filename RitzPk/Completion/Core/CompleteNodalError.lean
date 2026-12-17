import RitzPk.Completion.Core.CompleteNodalAssembly
import RitzPk.Completion.Core.PolynomialNodalTaylor
import RitzPk.Completion.Core.CellIntegralLocalization
import RitzPk.Completion.Core.H01RepresentativeError

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.FullMappedNodal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory Filter
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem piece_eq_sampled (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ)
    (i : Fin M.n) : piece M k f i=PolynomialNodal.sampledPiece M k f i := rfl

def valueError (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ) (x : E d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖interpolant M k f x-f x‖^2)

def gradientError (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ) (x : E d) : ℝ≥0∞ :=
  ENNReal.ofReal (‖gradient (interpolant M k f) x-gradient f x‖^2)

def errorEnergy (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, valueError M k f x)+∫⁻ x, gradientError M k f x

def coordinateDensity (M : MappedMesh Ω) (k : ℕ) (K : Set (E d)) (x : E d) : ℝ≥0∞ :=
  ∑ i : Fin M.n, (K∩(M.T i).cell).indicator
    (fun y => ENNReal.ofReal (‖fderiv ℝ (PolynomialNodal.coordinateField M k i) y-
      ContinuousLinearMap.id ℝ (E d)‖^2)) x

def coordinateCost (M : MappedMesh Ω) (k : ℕ) (K : Set (E d)) : ℝ≥0∞ :=
  CellIntegral.cost M (fun i x => ENNReal.ofReal
    (‖fderiv ℝ (PolynomialNodal.coordinateField M k i) x-
      ContinuousLinearMap.id ℝ (E d)‖^2)) K

theorem coordinateDensity_measurable (M : MappedMesh Ω) (k : ℕ)
    (K : Set (E d)) (hK : MeasurableSet K) :
    Measurable (coordinateDensity M k K) := by
  apply Finset.measurable_sum
  intro i _
  exact (ENNReal.continuous_ofReal.measurable.comp
    (((measurable_fderiv ℝ (PolynomialNodal.coordinateField M k i)).sub
      measurable_const).norm.pow_const 2)).indicator (hK.inter (M.T i).compactCell.measurableSet)

theorem coordinateDensity_lintegral (M : MappedMesh Ω) (k : ℕ)
    (K : Set (E d)) (hK : MeasurableSet K) :
    (∫⁻ x, coordinateDensity M k K x)=coordinateCost M k K := by
  unfold coordinateDensity coordinateCost CellIntegral.cost
  rw [lintegral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    exact lintegral_indicator (hK.inter (M.T i).compactCell.measurableSet) _
  · intro i _
    exact ((ENNReal.continuous_ofReal.measurable.comp
      (((measurable_fderiv ℝ (PolynomialNodal.coordinateField M k i)).sub
        measurable_const).norm.pow_const 2)).indicator
          (hK.inter (M.T i).compactCell.measurableSet))

theorem coordinateDensity_term_le (M : MappedMesh Ω) (k : ℕ)
    (K : Set (E d)) (i : Fin M.n) {x : E d}
    (hxK : x∈K) (hx : x∈(M.T i).cell) :
    ENNReal.ofReal (‖fderiv ℝ (PolynomialNodal.coordinateField M k i) x-
      ContinuousLinearMap.id ℝ (E d)‖^2) ≤ coordinateDensity M k K x := by
  have h := Finset.single_le_sum (fun j _ => bot_le : ∀ j∈(Finset.univ : Finset (Fin M.n)),
    (0 : ℝ≥0∞)≤(K∩(M.T j).cell).indicator
      (fun y => ENNReal.ofReal (‖fderiv ℝ (PolynomialNodal.coordinateField M k j) y-
        ContinuousLinearMap.id ℝ (E d)‖^2)) x) (Finset.mem_univ i)
  simpa only [Set.indicator_of_mem (show x ∈ K ∩ (M.T i).cell from ⟨hxK,hx⟩)] using! h

theorem ae_interpolant_gradient_eq_piece (R : FixedRealization Ω)
    (k : ℕ) (hk : 0<k) (f : E d → ℝ) (i : Fin R.mesh.n) :
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      gradient (interpolant R.mesh k f) x=
        gradient (PolynomialNodal.sampledPiece R.mesh k f i) x := by
  filter_upwards [CompatibleNodal.ae_cell_interior R i] with x hx
  have he : interpolant R.mesh k f =ᶠ[𝓝 x] PolynomialNodal.sampledPiece R.mesh k f i :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx)
      (fun y hy => interpolant_on_cell R k hk f i hy)
  simp only [gradient,he.fderiv_eq]

section Energy
variable (R : FixedRealization Ω) (k : ℕ) (hk : 0<k)
  {f : E d → ℝ} {B D : ℝ≥0} (hB : LipschitzWith B f)
  (hf : Differentiable ℝ f) (hD : LipschitzWith D (fderiv ℝ f))
  (K : Set (E d)) (hK : IsCompact K) (hKΩ : K⊆(Ω : Set (E d)))
  (hfK : tsupport f⊆K)
  (hstar : ∀ (i : Fin R.mesh.n) (a : BaryIndex d k),
    f (PolynomialNodal.physicalNode R.mesh i a)≠0 → (R.mesh.T i).cell⊆K)
  {C₀ C₁ r L H : ℝ} (hC₀ : 0≤C₀) (hC₁ : 0≤C₁)
  (valueBound : ∀ a : BaryIndex d k, ∀ z∈Icc (0 : Fin (d+1) → ℝ) 1,
    |PolynomialNodal.cardinalModel d k a z|≤C₀)
  (derivativeBound : ∀ a : BaryIndex d k, ∀ z∈Icc (0 : Fin (d+1) → ℝ) 1,
    ‖fderiv ℝ (PolynomialNodal.cardinalModel d k a) z‖≤C₁)
  (hr : 0<r) (hL : 0≤L) (hH : 0≤H)
  (hdiam : ∀ i, diam (R.mesh.T i).cell≤H)
  (href : ∀ i, r≤physicalInradius (R.mesh.T i).refCell)
  (hinverse : ∀ i, ((R.mesh.T i).cell∩K).Nonempty →
    ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
      diam (R.mesh.T i).cell*‖fderiv ℝ (R.mesh.T i).inverse x‖≤L)

include hk hB hKΩ hfK hstar hC₀ valueBound hH hdiam in
theorem valueError_le : ∀ x, valueError R.mesh k f x ≤
    K.indicator (fun _ => ENNReal.ofReal
      (((Fintype.card (BaryIndex d k) : ℝ)*C₀*(B : ℝ)*H)^2)) x := by
  intro x
  by_cases hxK : x∈K
  · have hc := subset_closure (hKΩ hxK)
    rw [R.mesh.cover] at hc
    obtain ⟨i,hi⟩ := mem_iUnion.mp hc
    rw [Set.indicator_of_mem hxK]
    apply ENNReal.ofReal_le_ofReal
    have hb := PolynomialNodal.sampledPiece_value_error k hC₀ valueBound R.mesh hk i hB hi
    have he : ‖interpolant R.mesh k f x-f x‖≤
        (Fintype.card (BaryIndex d k) : ℝ)*C₀*(B : ℝ)*H := by
      rw [interpolant_on_cell R k hk f i hi,piece_eq_sampled]
      exact hb.trans (mul_le_mul_of_nonneg_left (hdiam i) (by positivity))
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr he
  · have hg := interpolant_zero_outside R k f K hstar hxK
    have hf₀ := image_eq_zero_of_notMem_tsupport (fun h => hxK (hfK h))
    simp only [valueError,hg,Pi.zero_apply,hf₀,sub_self,norm_zero,zero_pow (by decide : 2≠0),
      ENNReal.ofReal_zero,Set.indicator_of_notMem hxK,le_refl]

include hk hB hf hD hK hKΩ hfK hstar hC₁ derivativeBound hr hL hH hdiam href hinverse in
theorem gradientError_le_ae : ∀ᵐ x ∂volume,
    gradientError R.mesh k f x ≤
      K.indicator (fun _ => ENNReal.ofReal
        (2*(((Fintype.card (BaryIndex d k) : ℝ)*C₁*(((d+1 : ℕ) : ℝ)/r)*
          (D : ℝ)*L)*H)^2)) x +
      ENNReal.ofReal (2*(B : ℝ)^2)*coordinateDensity R.mesh k K x := by
  have hc : ∀ i : Fin R.mesh.n, ∀ᵐ x ∂volume,
      x∈(R.mesh.T i).cell → x∈K →
        ‖gradient (interpolant R.mesh k f) x-gradient f x‖^2 ≤
          2*(((Fintype.card (BaryIndex d k) : ℝ)*C₁*(((d+1 : ℕ) : ℝ)/r)*
            (D : ℝ)*L)*H)^2 + 2*(B : ℝ)^2*
              ‖fderiv ℝ (PolynomialNodal.coordinateField R.mesh k i) x-
                ContinuousLinearMap.id ℝ (E d)‖^2 := by
    intro i
    by_cases hmeet : ((R.mesh.T i).cell∩K).Nonempty
    · have h := PolynomialNodal.sampledPiece_gradient_error_sq k hC₁ derivativeBound
        R hk i hB hf hD hr hL hH (href i) (hdiam i) (hinverse i hmeet)
      have he := ae_interpolant_gradient_eq_piece R k hk f i
      have hb : ∀ᵐ x ∂volume.restrict (R.mesh.T i).cell,
          ‖gradient (interpolant R.mesh k f) x-gradient f x‖^2 ≤
            2*(((Fintype.card (BaryIndex d k) : ℝ)*C₁*(((d+1 : ℕ) : ℝ)/r)*(D : ℝ)*L)*H)^2 +
              2*(B : ℝ)^2*‖fderiv ℝ (PolynomialNodal.coordinateField R.mesh k i) x-ContinuousLinearMap.id ℝ (E d)‖^2 := by
        filter_upwards [h,he] with x hx hex
        simpa only [hex] using hx
      exact ((ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mp hb).mono
        (fun _ hcell hx _ => hcell hx)
    · exact Eventually.of_forall (fun x hx hKx => (hmeet ⟨x,hx,hKx⟩).elim)
  filter_upwards [ae_all_iff.mpr hc] with x hx
  by_cases hxK : x∈K
  · have hclosure := subset_closure (hKΩ hxK)
    rw [R.mesh.cover] at hclosure
    obtain ⟨i,hi⟩ := mem_iUnion.mp hclosure
    have h := ENNReal.ofReal_le_ofReal (hx i hi hxK)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ)≤2*(B : ℝ)^2)] at h
    rw [Set.indicator_of_mem hxK]
    exact h.trans (add_le_add le_rfl
      (mul_le_mul_left' (coordinateDensity_term_le R.mesh k K i hxK hi) _))
  · have hs := interpolant_tsupport_subset R k f K hstar hK.isClosed
    have hg₀ : gradient (interpolant R.mesh k f) x=0 := by
      simp only [gradient,fderiv_of_notMem_tsupport ℝ (fun h => hxK (hs h)),map_zero]
    have hf₀ : gradient f x=0 := by
      simp only [gradient,fderiv_of_notMem_tsupport ℝ (fun h => hxK (hfK h)),map_zero]
    unfold gradientError
    rw [hg₀,hf₀,sub_self,norm_zero,zero_pow (by decide : 2≠0),
      ENNReal.ofReal_zero]
    exact bot_le

include hk hB hf hD hK hKΩ hfK hstar hC₀ hC₁ valueBound derivativeBound
  hr hL hH hdiam href hinverse in
theorem errorEnergy_le : errorEnergy R.mesh k f ≤
    ENNReal.ofReal (((Fintype.card (BaryIndex d k) : ℝ)*C₀*(B : ℝ)*H)^2)*volume K +
      ENNReal.ofReal (2*(((Fintype.card (BaryIndex d k) : ℝ)*C₁*(((d+1 : ℕ) : ℝ)/r)*
        (D : ℝ)*L)*H)^2)*volume K +
      ENNReal.ofReal (2*(B : ℝ)^2)*coordinateCost R.mesh k K := by
  have hv := lintegral_mono (μ := volume)
    (valueError_le R k hk hB K hKΩ hfK hstar hC₀ valueBound hH hdiam)
  have hg := lintegral_mono_ae
    (gradientError_le_ae R k hk hB hf hD K hK hKΩ hfK hstar
      hC₁ derivativeBound hr hL hH hdiam href hinverse)
  have hconst (a : ℝ≥0∞) : (∫⁻ x, K.indicator (fun _ : E d => a) x)=a*volume K := by
    rw [lintegral_indicator hK.measurableSet,lintegral_const,Measure.restrict_apply_univ]
  rw [hconst] at hv
  rw [lintegral_add_left' ((measurable_const.indicator hK.measurableSet).aemeasurable),
    hconst,lintegral_const_mul'' _ (coordinateDensity_measurable R.mesh k K hK.measurableSet).aemeasurable,
    coordinateDensity_lintegral R.mesh k K hK.measurableSet] at hg
  simpa only [errorEnergy,add_assoc] using add_le_add hv hg

end Energy
end RitzPk.Completion.FullMappedNodal
