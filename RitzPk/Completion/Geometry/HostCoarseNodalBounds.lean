import RitzPk.Completion.Geometry.HostCoarseInverse
import RitzPk.Completion.Geometry.HostDifferenceBounds
import RitzPk.Completion.Geometry.HostUnitSource

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation CompatibleNodal Set MeasureTheory Filter
open scoped Classical BigOperators NNReal ENNReal Distributions Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

private theorem coarse_gradient_zero_off_support (f : E d → ℝ) {x : E d}
    (hx : x∉tsupport f) : gradient f x=0 := by
  simp only [gradient,fderiv_of_notMem_tsupport ℝ hx,map_zero]

theorem coarse_referencePiece_derivative_bound (M : MappedMesh D)
    (f : E d → ℝ) (i : Fin M.n) {r B : ℝ} (hr : 0<r) (hB : 0≤B)
    (href : r≤physicalInradius (M.T i).refCell)
    (hnodes : ∀ a, ‖f (physicalVertex M i a)‖≤B) :
    ‖nodalDerivative (referenceBasis M i) (f ∘ physicalVertex M i)‖≤
      (((d+1 : ℕ) : ℝ)/r)*B := by
  calc
    _ ≤ ∑ a, ‖coordDerivative (referenceBasis M i) a‖*
        ‖f (physicalVertex M i a)‖ := nodalDerivative_norm_le _ _
    _ ≤ ∑ a, ‖coordDerivative (referenceBasis M i) a‖*B :=
      Finset.sum_le_sum (fun a _ =>
        mul_le_mul_of_nonneg_left (hnodes a) (norm_nonneg _))
    _ = (∑ a, ‖coordDerivative (referenceBasis M i) a‖)*B :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (reference_coord_sum_le M i hr href) hB

theorem coarse_piece_lipschitz (R : FixedRealization D) (f : E d → ℝ)
    (i : Fin R.mesh.n) {r B : ℝ} (hr : 0<r) (hB : 0≤B)
    (href : r≤physicalInradius (R.mesh.T i).refCell) {L : ℝ≥0}
    (hinv : LipschitzOnWith L (R.mesh.T i).inverse (R.mesh.T i).cell)
    (hnodes : ∀ a, ‖f (physicalVertex R.mesh i a)‖≤B) :
    LipschitzOnWith ⟨(((d+1 : ℕ) : ℝ)/r)*B*(L : ℝ),by positivity⟩
      (piece R.mesh f i) (R.mesh.T i).cell := by
  let A : ℝ≥0 := ⟨(((d+1 : ℕ) : ℝ)/r)*B,by positivity⟩
  have hreference : LipschitzWith A (referencePiece R.mesh f i) := by
    apply (referencePiece_lipschitz R.mesh f i).weaken
    exact NNReal.coe_le_coe.mp
      (coarse_referencePiece_derivative_bound R.mesh f i hr hB href hnodes)
  exact hreference.comp_lipschitzOnWith hinv

/-- Finite continuous selection keeps the common constant. It does not
sum the cell constants or multiply by the number of cells. -/
theorem coarse_interpolant_lipschitz (R : FixedRealization D) (f : E d → ℝ)
    (K : Set (E d)) (hKD : K⊆(D : Set (E d)))
    (hstar : ∀ i a, f (physicalVertex R.mesh i a)≠0 → (R.mesh.T i).cell⊆K)
    {A : ℝ≥0} (hpieces : ∀ i, LipschitzOnWith A (piece R.mesh f i) (R.mesh.T i).cell) :
    LipschitzWith A (interpolant R.mesh f) := by
  choose g hg he using fun i => (hpieces i).extend_real
  let family : Option (Fin R.mesh.n) → E d → ℝ
    | none => fun _ => 0
    | some i => g i
  have hfamily : ∀ i, LipschitzWith A (family i) := by
    rintro (_ | i)
    · apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [family,dist_self]
      positivity
    · exact hg i
  have hselect : ∀ x∈(univ : Set (E d)),
      ∃ i, interpolant R.mesh f x=family i x := by
    intro x _
    unfold interpolant
    split_ifs with h
    · exact ⟨some h.choose,he h.choose h.choose_spec⟩
    · exact ⟨none,rfl⟩
  apply lipschitzOnWith_univ.mp
  exact RitzMain.Geometry.Suspension.finiteScalarSelection_lipschitzOn_convex
    convex_univ (interpolant_continuous R f K hstar hKD).continuousOn hfamily hselect

theorem coarse_interpolant_nodal_cap (R : FixedRealization D) (f : E d → ℝ)
    {B : ℝ} (hB : 0≤B)
    (hnodes : ∀ i a, ‖f (physicalVertex R.mesh i a)‖≤B) :
    ∀ x, ‖interpolant R.mesh f x‖≤B := by
  intro x
  unfold interpolant
  split_ifs with h
  · apply nodal_norm_le
    · rw [referenceBasis_hull]
      exact (R.mesh.T h.choose).mapsInverse h.choose_spec
    · exact hnodes h.choose
  · simpa only [norm_zero] using hB

/-- Full-space membership of the exact compactSourceH01 graph used by
the high-oscillation analytic consumer. No independently chosen dual. -/
theorem coarse_compactSourceH01_mem (R : FixedRealization D) (f : E d → ℝ)
    (k : ℕ) (hk : 1≤k) {A : ℝ≥0}
    (hLip : LipschitzWith A (interpolant R.mesh f))
    (hcompact : HasCompactSupport (interpolant R.mesh f))
    (hin : tsupport (interpolant R.mesh f)⊆(D : Set (E d))) :
    compactSourceH01 hLip hcompact D hin ∈ (R.mesh.pkStage k).V := by
  have hu := MemLp.coeFn_toLp (hLip.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) hcompact)
  apply (mem_fullMappedP_iff D (fun _ : Fin R.mesh.n => k) R.mesh.T _).mpr
  intro i
  obtain ⟨c,hc⟩ := totalDegreeSpace_mono hk
    (affineMap_mem_totalDegree_one (referencePiece R.mesh f i))
  refine ⟨c,(hu.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_⟩
  apply (ae_restrict_iff' (R.mesh.T i).compactCell.measurableSet).mpr
  exact Eventually.of_forall (fun x hx => by
    rw [interpolant_on_cell R f i hx]
    exact congrFun hc.symm ((R.mesh.T i).inverse x))

/-- An actual compact Lipschitz graph has an explicit L1-gradient cost
on every containing open domain. Its support volume is finite before
any real-valued measure conversion is used. -/
theorem compactSourceH01_gradient_L1_bound {f : E d → ℝ} {A : ℝ≥0}
    (hf : LipschitzWith A f) (hs : HasCompactSupport f)
    (hin : tsupport f⊆(D : Set (E d))) (K : Set (E d)) (hK : IsCompact K)
    (hsK : tsupport f⊆K) :
    (∫ x in (D : Set (E d)), ‖H01_gradient D (compactSourceH01 hf hs D hin) x‖)≤
      (A : ℝ)*(volume K).toReal := by
  have hgf : Integrable (fun x : E d => ‖gradient f x‖) volume :=
    (memLp_one_iff_integrable.mp
      (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 1)).norm
  have hdom : Integrable (K.indicator (fun _ : E d => (A : ℝ))) volume :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have hg : ∀ x, ‖gradient f x‖≤K.indicator (fun _ => (A : ℝ)) x := by
    intro x
    by_cases hx : x∈K
    · rw [indicator_of_mem hx]
      exact gradient_lipschitz_bound hf x
    · rw [indicator_of_notMem hx,coarse_gradient_zero_off_support f (fun h => hx (hsK h)),norm_zero]
  calc
    _ = ∫ x in (D : Set (E d)), ‖gradient f x‖ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (compactSourceH01_gradient_ae hf hs D hin)] with x hx
      rw [hx]
    _ ≤ ∫ x : E d, ‖gradient f x‖ :=
      setIntegral_le_integral hgf (Eventually.of_forall (fun _ => norm_nonneg _))
    _ ≤ ∫ x : E d, K.indicator (fun _ => (A : ℝ)) x :=
      integral_mono hgf hdom hg
    _ = (A : ℝ)*(volume K).toReal := by
      rw [integral_indicator hK.measurableSet]
      simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]

theorem compactSourceH01_gradient_L2_bound {f : E d → ℝ} {A : ℝ≥0}
    (hf : LipschitzWith A f) (hs : HasCompactSupport f)
    (hin : tsupport f⊆(D : Set (E d))) (K : Set (E d)) (hK : IsCompact K)
    (hsK : tsupport f⊆K) :
    ‖H01_gradient D (compactSourceH01 hf hs D hin)‖≤
      (A : ℝ)*Real.sqrt (volume K).toReal := by
  have hsq : Integrable (fun x : E d => ‖gradient f x‖^2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2).1).mp
      (RitzMain.Analysis.WeakGradient.compact_lipschitz_memLp_gradient hf hs 2)
  have hdom : Integrable (K.indicator (fun _ : E d => (A : ℝ)^2)) volume :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have hb : (∫ x : E d, ‖gradient f x‖^2)≤(A : ℝ)^2*(volume K).toReal := by
    calc
      _ ≤ ∫ x : E d, K.indicator (fun _ => (A : ℝ)^2) x := by
        apply integral_mono hsq hdom
        intro x
        by_cases hx : x∈K
        · rw [indicator_of_mem hx]
          exact (sq_le_sq₀ (norm_nonneg _) A.coe_nonneg).mpr (gradient_lipschitz_bound hf x)
        · dsimp only
          rw [indicator_of_notMem hx,coarse_gradient_zero_off_support f (fun h => hx (hsK h))]
          simp only [norm_zero,zero_pow (by decide : 2≠0),le_refl]
      _ = _ := by
        rw [integral_indicator hK.measurableSet]
        simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_comm]
  rw [compactSourceH01_gradient_size]
  change Real.sqrt _≤_
  calc
    _ ≤ Real.sqrt ((A : ℝ)^2*(volume K).toReal) := Real.sqrt_le_sqrt hb
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq A.coe_nonneg]

theorem exists_coarse_nodal_reaction_constant (d k : ℕ) (hk : 1≤k)
    (r : ℝ) (hr : 0<r) (L : ℝ≥0) :
    ∃ C : ℝ, 0<C ∧ ∀ (D : TopologicalSpace.Opens (E d)) (R : FixedRealization D),
      (∀ i, r≤physicalInradius (R.mesh.T i).refCell) →
      (∀ i, LipschitzOnWith L (R.mesh.T i).inverse (R.mesh.T i).cell) →
      ∀ (f : E d → ℝ) (A : ℝ≥0) (hf : LipschitzWith A f)
        (hs : HasCompactSupport f) (hin : tsupport f⊆(D : Set (E d)))
        (K : Set (E d)) (hK : IsCompact K), tsupport f⊆K →
      ∀ v : FreeMappedProbe R.mesh (fun _=>k), freeMappedSup v≠⊤ →
        |freeMappedPair v (compactSourceH01 hf hs D hin)|≤
          (C*(A : ℝ)*(volume K).toReal)*(freeMappedSup v).toReal := by
  obtain ⟨C,hC,hbound⟩ := exists_uniform_freeProbe_reaction_bound d k hk r hr L
  refine ⟨C,hC,?_⟩
  intro D R href hinv f A hf hs hin K hK hsK v hv
  have h := (hbound D R href hinv v (compactSourceH01 hf hs D hin) hv).trans
    (mul_le_mul_of_nonneg_left (compactSourceH01_gradient_L1_bound hf hs hin K hK hsK)
      (mul_nonneg hC.le ENNReal.toReal_nonneg))
  convert! h using 1 <;> ring

end RitzPk.Completion.Geometry.Host
