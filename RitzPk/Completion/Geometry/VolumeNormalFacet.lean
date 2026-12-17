import RitzPk.Completion.Geometry.PieceNormalDomainAgreement
import RitzPk.Completion.Geometry.PieceNormalTangentialEstimate

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.VolumeNormal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter PieceNormal
open scoped Topology Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- If two forms annihilate the chords of the same facet, the kernel
of the nonzero one lies in the kernel of the other. -/
theorem kernel_inclusion (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (s : Finset (Fin (d+1))) (hs : s.card = d) (ξ : E d)
    (L M : E d →L[ℝ] ℝ) (hne : L ≠ 0)
    (hL : ∀ j ∈ s, L (b j-ξ) = 0) (hM : ∀ j ∈ s, M (b j-ξ) = 0) :
    ∀ v, L v = 0 → M v = 0 := by
  obtain ⟨o,ho⟩ : ∃ o : Fin (d+1), o ∉ s := by
    by_contra h
    push_neg at h
    rw [Finset.eq_univ_of_forall h,Finset.card_univ,Fintype.card_fin] at hs
    omega
  have he : s = Finset.univ.erase o := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => ho (h ▸ hj),Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
        Fintype.card_fin,hs]
      omega
  have hj (j : Fin (d+1)) (h : j ≠ o) : j ∈ s := by
    rw [he]
    exact Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
  have hnonzero : L (b o-ξ) ≠ 0 := by
    intro hz
    apply hne
    apply continuousLinearMap_eq_of_affineBasis_chords b ξ
    intro j
    rw [ContinuousLinearMap.zero_apply]
    by_cases h : j = o
    · rw [h,hz]
    · exact hL j (hj j h)
  have hcross : L (b o-ξ) • M = M (b o-ξ) • L := by
    apply continuousLinearMap_eq_of_affineBasis_chords b ξ
    intro j
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
    by_cases h : j = o
    · subst j
      exact mul_comm _ _
    · rw [hL j (hj j h),hM j (hj j h),mul_zero,mul_zero]
  intro v hv
  have hv' : L (b o-ξ)*M v = M (b o-ξ)*L v :=
    congrArg (fun A : E d →L[ℝ] ℝ => A v) hcross
  rw [hv,mul_zero] at hv'
  exact (mul_eq_zero.mp hv').resolve_left hnonzero

/-- The derivative paired with a true outward normal annihilates
every chord of a closed convex reference set mapped into the frontier. -/
theorem chord {K : Set (E d)} (hK : Convex ℝ K) {F : E d → E d}
    (hfront : MapsTo F K (frontier (Ω : Set (E d))))
    {ξ n : E d} (hξ : ξ ∈ K) (hF : DifferentiableAt ℝ F ξ)
    (hn : IsOutwardNormal Ω (F ξ) n) :
    ∀ η ∈ K, ((innerSL ℝ n).comp (fderiv ℝ F ξ)) (η-ξ) = 0 := by
  obtain ⟨_,U,f,a,hU,hxU,hf,hfzero,ha,hside,hgradient⟩ := hn
  have hfat := (hf.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
  have hlocal : ∀ᶠ η in 𝓝 ξ, η ∈ K → (f ∘ F) η = 0 := by
    filter_upwards [hF.continuousAt.eventually (hU.mem_nhds hxU)] with η hηU hη
    exact localDefiningFunction_zero_on_frontier hU hf.continuousOn hside
      (hfront hη) hηU
  intro η hη
  have heq := derivative_eq_on_convex_chord_of_eventually hK hξ
    (f := f ∘ F) (g := fun _ => (0 : ℝ)) hlocal hfzero
    (hfat.hasFDerivAt.comp ξ hF.hasFDerivAt) (hasFDerivAt_const (0 : ℝ) ξ) hη
  have hz : a*inner ℝ n (fderiv ℝ F ξ (η-ξ)) = 0 := by
    rw [← real_inner_smul_left,← hgradient,inner_gradient_left]
    exact heq
  exact (mul_eq_zero.mp hz).resolve_left ha.ne'

/-- Compare acute unit outward normals on the same actual volume facet.
The inverse derivative appears only as a multiplicative constant. -/
theorem compare (R : FixedRealization Ω) (i : Fin R.mesh.n)
    (reg : RegularCellExtension (R.mesh.T i) 1)
    (s : Finset (Fin (d+1))) (hs : s.card = d)
    (hfront : R.mesh.physicalFace i s ⊆ frontier (Ω : Set (E d)))
    {ξ η n m : E d} (hξ : ξ ∈ R.mesh.referenceFace i s)
    (hη : η ∈ R.mesh.referenceFace i s)
    (hn : IsOutwardNormal Ω ((R.mesh.T i).forward ξ) n)
    (hm : IsOutwardNormal Ω ((R.mesh.T i).forward η) m)
    (hangle : 0 ≤ inner ℝ n m) :
    dist n m ≤ 2*‖determinantInverse (fderiv ℝ (R.mesh.T i).forward ξ)‖*
      ‖fderiv ℝ (R.mesh.T i).forward ξ-fderiv ℝ (R.mesh.T i).forward η‖ := by
  let F := (R.mesh.T i).forward
  let A := fderiv ℝ F ξ
  let B := determinantInverse A
  let G := fderiv ℝ F η
  let L := (innerSL ℝ n).comp A
  let M := (innerSL ℝ m).comp G
  let b := FixedChart.referenceBasis R.mesh i
  have hdet : A.det ≠ 0 := by
    obtain ⟨e,he⟩ := reg.nonsingular ξ (FixedChart.referenceFace_subset _ _ _ hξ)
    change (fderiv ℝ (R.mesh.T i).forward ξ).det ≠ 0
    rw [he]
    exact det_ne_zero_of_continuousLinearEquiv e
  have hAB : A.comp B = ContinuousLinearMap.id ℝ (E d) :=
    operator_comp_determinantInverse hdet
  have hright (w : E d) : A (B w) = w := by
    simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using
      congrArg (fun D : E d →L[ℝ] E d => D w) hAB
  have hne : L ≠ 0 := by
    have h : L (B n) = 1 := by
      change inner ℝ n (A (B n)) = 1
      rw [hright,real_inner_self_eq_norm_sq,hn.1,one_pow]
    intro hz
    rw [hz,ContinuousLinearMap.zero_apply] at h
    exact zero_ne_one h
  have hd (x : E d) (hx : x ∈ R.mesh.referenceFace i s) :
      DifferentiableAt ℝ F x :=
    (reg.regular.contDiffAt (reg.neighborhood_open.mem_nhds
      (reg.contains (FixedChart.referenceFace_subset _ _ _ hx)))).differentiableAt
        (by norm_num)
  have hmap : MapsTo F (R.mesh.referenceFace i s) (frontier (Ω : Set (E d))) := by
    intro x hx
    exact hfront ⟨x,hx,rfl⟩
  have hc : Convex ℝ (R.mesh.referenceFace i s) := convex_convexHull ℝ _
  have ha (j : Fin (d+1)) (hj : j ∈ s) : b j ∈ R.mesh.referenceFace i s :=
    subset_convexHull ℝ _ (mem_image_of_mem _ hj)
  have hL : ∀ j ∈ s, L (b j-ξ) = 0 :=
    fun j hj => chord hc hmap hξ (hd ξ hξ) hn _ (ha j hj)
  have hM : ∀ j ∈ s, M (b j-ξ) = 0 := by
    intro j hj
    have hch : ∀ z ∈ R.mesh.referenceFace i s, M (z-η) = 0 :=
      chord hc hmap hη (hd η hη) hm
    rw [show b j-ξ = (b j-η)-(ξ-η) by abel,map_sub,hch _ (ha j hj),hch _ hξ,sub_self]
  apply unit_normal_comparison_of_tangent_maps (LinearMap.ker L.toLinearMap)
    A B A G hn.1 hm.1 hangle hAB
  · intro w hw
    change inner ℝ n (A (B w)) = 0
    rwa [hright]
  · exact fun _ _ => rfl
  · exact fun v hv => kernel_inclusion b s hs ξ L M hne hL hM v hv

/-- One fixed compact cell supplies the inverse derivative bound. -/
theorem inverse_bound (R : FixedRealization Ω) (i : Fin R.mesh.n)
    (reg : RegularCellExtension (R.mesh.T i) 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ ξ ∈ (R.mesh.T i).refCell,
      ‖determinantInverse (fderiv ℝ (R.mesh.T i).forward ξ)‖ ≤ K := by
  have hcompact : IsCompact (R.mesh.T i).refCell := by
    rw [R.mesh.refSimplex]
    exact (Set.finite_range _).isCompact_convexHull ℝ
  have hI : ContinuousOn
      (fun ξ => determinantInverse (fderiv ℝ (R.mesh.T i).forward ξ))
      (R.mesh.T i).refCell := by
    apply determinantInverse_continuousOn.comp
      ((reg.regular.continuousOn_fderiv_of_isOpen reg.neighborhood_open le_rfl).mono
        reg.contains)
    intro x hx
    obtain ⟨e,he⟩ := reg.nonsingular x hx
    change (fderiv ℝ (R.mesh.T i).forward x).det ≠ 0
    rw [he]
    exact det_ne_zero_of_continuousLinearEquiv e
  obtain ⟨K,hK⟩ := hcompact.exists_bound_of_continuousOn hI
  exact ⟨max 1 K,zero_lt_one.trans_le (le_max_left _ _),
    fun ξ hξ => (hK ξ hξ).trans (le_max_right _ _)⟩

end RitzPk.Completion.Geometry.VolumeNormal
