import RitzPk.Geometry.FlatFacetChart
import RitzPk.Polynomial.HarmonicTransmission
import RitzMain.Interface.Facet.UnitFacetSlab
import RitzMain.Realization.LocalFacetSimilarity
import RitzMain.Realization.OrthogonalFacetChart

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev MeasureTheory Set
open scoped BigOperators Distributions ContDiff

variable {m : ℕ}

def flatProductCoordinates (m : ℕ) : E (m+1) ≃ₗᵢ[ℝ] FacetAmbient m :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m := m) (n := 1)).symm).trans <|
    (PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : Fin m ⊕ Fin 1 => ℝ)).trans <|
    LinearIsometryEquiv.withLpProdCongr 2 (LinearIsometryEquiv.refl ℝ (FacetBase m))
      RitzMain.Analysis.coneFinOneToReal

namespace FlatFacetChart
variable (C : FlatFacetChart m)

def basis : OrthonormalBasis (Fin (m+1)) ℝ (E (m+1)) :=
  (EuclideanSpace.basisFun (Fin (m+1)) ℝ).map ((flatProductCoordinates m).trans C.orthogonal)

/-- Coordinate statements to be checked against the pinned PiLp API.
No orientation choice for the adjacent cells is hidden here. -/
theorem basis_castSucc (i : Fin m) : C.basis i.castSucc =
    C.tangent (EuclideanSpace.basisFun (Fin m) ℝ i) := by
  rw [tangent_apply]
  unfold basis
  rw [OrthonormalBasis.map_apply, LinearIsometryEquiv.trans_apply]
  apply congrArg C.orthogonal
  change flatProductCoordinates m (EuclideanSpace.basisFun (Fin (m+1)) ℝ i.castSucc) = _
  apply (WithLp.linearEquiv 2 ℝ (FacetBase m × ℝ)).injective
  ext j <;> simp [flatProductCoordinates, RitzMain.Analysis.coneFinOneToReal,
    EuclideanSpace.basisFun_apply]
  · change (PiLp.single 2 (Sum.inl i : Fin m ⊕ Fin 1) (1 : ℝ) :
      EuclideanSpace ℝ (Fin m ⊕ Fin 1)) (Sum.inl j) = _
    simp
  · change (PiLp.single 2 (Sum.inl i : Fin m ⊕ Fin 1) (1 : ℝ) :
      EuclideanSpace ℝ (Fin m ⊕ Fin 1)) (Sum.inr 0) = _
    simp

theorem basis_last : C.basis (Fin.last m) = C.normal := by
  unfold basis normal
  rw [OrthonormalBasis.map_apply, LinearIsometryEquiv.trans_apply]
  apply congrArg C.orthogonal
  change flatProductCoordinates m (EuclideanSpace.basisFun (Fin (m+1)) ℝ (Fin.last m)) = _
  apply (WithLp.linearEquiv 2 ℝ (FacetBase m × ℝ)).injective
  ext j <;> simp [flatProductCoordinates, RitzMain.Analysis.coneFinOneToReal,
    EuclideanSpace.basisFun_apply]
  · change (PiLp.single 2 (Sum.inr 0 : Fin m ⊕ Fin 1) (1 : ℝ) :
      EuclideanSpace ℝ (Fin m ⊕ Fin 1)) (Sum.inl j) = _
    simp
  · change (PiLp.single 2 (Sum.inr 0 : Fin m ⊕ Fin 1) (1 : ℝ) :
      EuclideanSpace ℝ (Fin m ⊕ Fin 1)) (Sum.inr 0) = _
    simp

/-- Fubini in a rigid physical chart with an arbitrary interval. -/
theorem cylinder_integral {K : Set (FacetBase m)} (hK : IsCompact K) (a b : ℝ)
    {f : E (m+1) → ℝ} (hf : Continuous f) :
    (∫ x in C.cylinder K a b, f x) = ∫ y in K, ∫ t in Icc a b, f (C.point y t) := by
  let A : Set (FacetAmbient m) := WithLp.toLp 2 '' (K ×ˢ Icc a b)
  have hA : IsCompact A := (hK.prod isCompact_Icc).image
    (WithLp.prod_continuous_toLp 2 (FacetBase m) ℝ)
  have hchange := integral_facetSimilarity_on C.orthogonal C.origin
    (H := 1) one_pos hA f
  simp only [one_smul,one_pow,inv_one,one_mul] at hchange
  have hset : (fun z : FacetAmbient m => C.origin+C.orthogonal z) '' A =
      C.cylinder K a b := by
    rw [show A = WithLp.toLp 2 '' (K ×ˢ Icc a b) from rfl,Set.image_image]
    rfl
  rw [hset] at hchange
  rw [← hchange]
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ (FacetBase m) ℝ).symm
  have he : MeasurableEmbedding (WithLp.toLp 2 : FacetBase m × ℝ → FacetAmbient m) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [show A = WithLp.toLp 2 '' (K ×ˢ Icc a b) from rfl,
    (WithLp.volume_preserving_toLp (FacetBase m) ℝ).setIntegral_image_emb he]
  exact setIntegral_prod (f ∘ fun z : FacetBase m × ℝ => C.point z.1 z.2)
    ((hf.comp C.point_continuous).continuousOn.integrableOn_compact (hK.prod isCompact_Icc))

/-- Zero integral of a tangential derivative on a compact base containing
its whole smooth slice support, by the existing compact-test IBP. -/
theorem integral_tangent_slice_zero {K : Set (FacetBase m)}
    {f : E (m+1) → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ)
    (hsupp : tsupport (fun y => f (C.point y t)) ⊆ K) (hK : IsCompact K)
    (v : FacetBase m) : (∫ y in K, directional (C.tangent v) f (C.point y t)) = 0 := by
  let g : FacetBase m → ℝ := fun y => f (C.point y t)
  have hg : ContDiff ℝ ∞ g := hf.comp (C.point_slice_smooth t)
  have hgs : HasCompactSupport g := hK.of_isClosed_subset isClosed_closure hsupp
  let ψ : TestFunction (⊤ : TopologicalSpace.Opens (FacetBase m)) ℝ ⊤ :=
    ⟨g,hg,hgs,by simp⟩
  have hD (y : FacetBase m) : fderiv ℝ g y v = directional (C.tangent v) f (C.point y t) := by
    change fderiv ℝ (f ∘ fun u => C.point u t) y v = _
    rw [((hf.differentiable (by simp) _).hasFDerivAt.comp y (C.point_hasFDerivAt t y)).fderiv]
    rfl
  simp_rw [← hD]
  have hfull := smooth_integral_gradient_test (fun _ : FacetBase m => (1:ℝ)) contDiff_const ψ v
  simp only [one_mul,gradient, fderiv_const_apply,map_zero,inner_zero_left,zero_mul,integral_zero,neg_zero] at hfull
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hfull
  · intro y hy
    rw [fderiv_of_notMem_tsupport ℝ (fun hh => hy (hsupp hh))]
    rfl

/-- Tangential divergence vanishes after integrating the actual cylinder.
The compact slice assumption follows below from a single support bound. -/
theorem integral_tangent_cylinder_zero {K : Set (FacetBase m)} (hK : IsCompact K)
    (a b : ℝ) {f : E (m+1) → ℝ} (hf : ContDiff ℝ ∞ f) (v : FacetBase m)
    (hsupp : ∀ t ∈ Icc a b, tsupport (fun y => f (C.point y t)) ⊆ K) :
    (∫ x in C.cylinder K a b, directional (C.tangent v) f x) = 0 := by
  have hc₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hcont : Continuous (directional (C.tangent v) f) :=
    (hc₁.continuous_fderiv (by norm_num)).clm_apply continuous_const
  rw [C.cylinder_integral hK a b hcont]
  have hi : IntegrableOn (fun z : FacetBase m × ℝ => directional (C.tangent v) f (C.point z.1 z.2))
      (K ×ˢ Icc a b) (volume.prod volume) :=
    (hcont.comp C.point_continuous).continuousOn.integrableOn_compact (hK.prod isCompact_Icc)
  rw [IntegrableOn,← Measure.prod_restrict] at hi
  rw [integral_integral_swap hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact C.integral_tangent_slice_zero hf t (hsupp t ht) hK v

/-- Normal derivative has the exact endpoint difference, not a trace norm
bound. The lower and upper signs are essential for transmission. -/
theorem integral_normal_cylinder {K : Set (FacetBase m)} (hK : IsCompact K)
    {a b : ℝ} (hab : a ≤ b) {f : E (m+1) → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x in C.cylinder K a b, directional C.normal f x) =
      ∫ y in K, f (C.point y b)-f (C.point y a) := by
  have hc₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hcont : Continuous (directional C.normal f) :=
    (hc₁.continuous_fderiv (by norm_num)).clm_apply continuous_const
  rw [C.cylinder_integral hK a b hcont]
  apply integral_congr_ae
  filter_upwards [] with y
  have hD (t : ℝ) : HasDerivAt (fun s => f (C.point y s))
      (directional C.normal f (C.point y t)) t :=
    ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (C.point_hasDerivAt y t))
  have hc : Continuous (fun t => directional C.normal f (C.point y t)) :=
    hcont.comp (continuous_iff_continuousAt.mpr fun t => (C.point_hasDerivAt y t).continuousAt)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hc.intervalIntegrable a b)

/-- Actual Green formula for a harmonic polynomial and a compactly
localized smooth test. `hslice` restricts values of the test, not the
normal derivative of the polynomial. -/
theorem harmonic_cylinder_Green {K : Set (FacetBase m)} (hK : IsCompact K)
    {a b : ℝ} (hab : a ≤ b) {k : ℕ} {p φ : E (m+1) → ℝ}
    (hp : p ∈ totalDegreeSpace (m+1) k) (hLap : polynomialLaplacian p = 0)
    (hφ : ContDiff ℝ ∞ φ)
    (hslice : ∀ y ∉ K, ∀ t ∈ Icc a b, φ (C.point y t) = 0) :
    (∫ x in C.cylinder K a b, inner ℝ (gradient p x) (gradient φ x)) =
      ∫ y in K, (directional C.normal p (C.point y b))*φ (C.point y b) -
        (directional C.normal p (C.point y a))*φ (C.point y a) := by
  classical
  let Q : Fin (m+1) → E (m+1) → ℝ := fun i => directional (C.basis i) p * φ
  have hQ (i : Fin (m+1)) : ContDiff ℝ ∞ (Q i) :=
    (totalDegree_contDiff (directional_totalDegree_mem (C.basis i) hp)).mul hφ
  have hdiv (x : E (m+1)) : inner ℝ (gradient p x) (gradient φ x) =
      ∑ i, directional (C.basis i) (Q i) x := by
    rw [inner_gradients_eq_sum C.basis]
    have hprod (i : Fin (m+1)) : directional (C.basis i) (Q i) =
        directional (C.basis i) (directional (C.basis i) p) * φ +
        directional (C.basis i) p * directional (C.basis i) φ :=
      directional_mul _ ((totalDegree_contDiff (directional_totalDegree_mem _ hp)).differentiable (by simp))
        (hφ.differentiable (by simp))
    simp_rw [hprod,Pi.add_apply,Pi.mul_apply,Finset.sum_add_distrib,← Finset.sum_mul]
    have hz := congrFun (basisLaplacian_eq_zero_of_polynomialLaplacian_eq_zero C.basis hp hLap) x
    simp only [basisLaplacian, Finset.sum_apply, Pi.zero_apply] at hz
    rw [hz,zero_mul,zero_add]
  simp_rw [hdiv]
  have hQcont (i : Fin (m+1)) : Continuous (directional (C.basis i) (Q i)) := by
    have hc : ContDiff ℝ 1 (Q i) := (hQ i).of_le (by simp)
    exact (hc.continuous_fderiv (by norm_num)).clm_apply continuous_const
  rw [integral_finsetSum _ (fun i _ => (hQcont i).continuousOn.integrableOn_compact (C.cylinder_compact hK a b)),
    Fin.sum_univ_castSucc]
  have ht (i : Fin m) : (∫ x in C.cylinder K a b, directional (C.basis i.castSucc) (Q i.castSucc) x) = 0 := by
    rw [C.basis_castSucc]
    apply C.integral_tangent_cylinder_zero hK a b (hQ i.castSucc)
    intro t ht
    apply closure_minimal _ hK.isClosed
    intro y hy
    by_contra hyK
    exact hy (by change directional (C.basis i.castSucc) p (C.point y t)*φ (C.point y t) = 0
                 rw [hslice y hyK t ht,mul_zero])
  simp_rw [ht,Finset.sum_const_zero,zero_add,C.basis_last]
  rw [C.integral_normal_cylinder hK hab (hQ (Fin.last m))]
  simp [Q,C.basis_last]

end FlatFacetChart
end RitzPk
