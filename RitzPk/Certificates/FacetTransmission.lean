import RitzPk.Analysis.FlatFacetFlux
import RitzPk.Certificates.PolynomialPairObservation

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators Distributions ContDiff ENNReal
variable {d m : ℕ}

/-- Localize the complete mixed cell pairing to two physical measurable
pieces that contain the entire test support together. Other cells are
removed only using the AE-disjoint partition. -/
theorem smoothMatchedPair_eq_two_pieces {ι : Type*} [Fintype ι]
    {degree : ι → ℕ} {cells : ι → Set (E d)}
    (p : matchedLocalPk degree cells) (φ : E d → ℝ)
    (hmeas : ∀ i, MeasurableSet (cells i))
    (hdisj : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
    (i j : ι) (hij : i ≠ j) {A B : Set (E d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAi : A ⊆ cells i) (hBj : B ⊆ cells j) (hsupp : tsupport φ ⊆ A ∪ B) :
    smoothMatchedPair φ p =
      (∫ x in A, inner ℝ (gradient (p.val i).val x) (gradient φ x)) +
      (∫ x in B, inner ℝ (gradient (p.val j).val x) (gradient φ x)) := by
  classical
  let f : ι → E d → ℝ := fun s x => inner ℝ (gradient φ x) (gradient (p.val s).val x)
  have hfzero (s : ι) (x : E d) (hx : x ∉ A ∪ B) : f s x = 0 := by
    simp [f,gradient,fderiv_of_notMem_tsupport ℝ (fun h => hx (hsupp h))]
  have hae (s t : ι) (hst : s ≠ t) : ∀ᵐ x ∂(volume : Measure (E d)), x ∉ cells s ∩ cells t := by
    rw [ae_iff]
    simpa only [not_not] using! (hdisj hst : volume (cells s ∩ cells t) = 0)
  have hl (s t : ι) (hst : s ≠ t) {U V : Set (E d)}
      (hU : MeasurableSet U) (hUs : U ⊆ cells s) (hVt : V ⊆ cells t)
      (h : ∀ x ∉ U ∪ V, f s x = 0) : ∫ x in cells s, f s x = ∫ x in U, f s x := by
    rw [← integral_indicator (hmeas s),← integral_indicator hU]
    apply integral_congr_ae
    filter_upwards [hae s t hst] with x hx
    by_cases hu : x ∈ U
    · simp [Set.indicator_of_mem hu, Set.indicator_of_mem (hUs hu)]
    · by_cases hs : x ∈ cells s
      · have hv : x ∉ V := fun hv => hx ⟨hs,hVt hv⟩
        simp [Set.indicator_of_mem hs,Set.indicator_of_notMem hu,h x (by simp [hu,hv])]
      · simp [Set.indicator_of_notMem hs,Set.indicator_of_notMem hu]
  have hi := hl i j hij hA hAi hBj (hfzero i)
  have hj := hl j i hij.symm hB hBj hAi (by simpa [union_comm] using hfzero j)
  have hz (s : ι) (hsi : s ≠ i) (hsj : s ≠ j) : ∫ x in cells s,f s x = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (hae s i hsi),ae_restrict_of_ae (hae s j hsj),
      ae_restrict_mem (hmeas s)] with x hxi hxj hxs
    apply hfzero s x
    rintro (hx | hx)
    · exact hxi ⟨hxs,hAi hx⟩
    · exact hxj ⟨hxs,hBj hx⟩
  change (∑ s,∫ x in cells s,f s x) = _
  have hsum : (∑ s,∫ x in cells s,f s x) = ∑ s ∈ ({i,j} : Finset ι),∫ x in cells s,f s x := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro s hs hnot
    apply hz s <;> intro he <;> apply hnot <;> simp [he]
  rw [hsum,Finset.sum_pair hij,hi,hj]
  simp only [f,real_inner_comm (gradient φ _)]

namespace FlatFacetChart
variable (C : FlatFacetChart m)

def productTest (ψ : FacetBase m → ℝ) (χ : ℝ → ℝ) (x : E (m+1)) : ℝ :=
  ψ (C.inversePair x).1 * χ (C.inversePair x).2

@[simp] theorem productTest_point (ψ : FacetBase m → ℝ) (χ : ℝ → ℝ)
    (y : FacetBase m) (t : ℝ) : C.productTest ψ χ (C.point y t) = ψ y*χ t := by
  simp [productTest]

theorem productTest_smooth {ψ : FacetBase m → ℝ} {χ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (C.productTest ψ χ) :=
  (hψ.comp C.inversePair_smooth.fst).mul (hχ.comp C.inversePair_smooth.snd)

theorem productTest_support {ψ : FacetBase m → ℝ} {χ : ℝ → ℝ}
    (hψ : HasCompactSupport ψ) {a b : ℝ} (hχ : tsupport χ ⊆ Icc a b) :
    tsupport (C.productTest ψ χ) ⊆ C.cylinder (tsupport ψ) a b := by
  apply closure_minimal _ (C.cylinder_compact hψ a b).isClosed
  intro x hx
  let z := C.inversePair x
  have hn : ψ z.1*χ z.2 ≠ 0 := hx
  have hy : z.1 ∈ tsupport ψ := subset_closure (left_ne_zero_of_mul hn)
  have ht : z.2 ∈ Icc a b := hχ (subset_closure (right_ne_zero_of_mul hn))
  exact ⟨z,⟨hy,ht⟩,C.point_inversePair x⟩

/-- Two full harmonic cell polynomials. A whole open tangential patch
has a uniform isolated cylinder of positive height. All tests in the
actual frame are used, not only tests vanishing at the facet. -/
theorem normal_jump_zero_of_matched_tests {ι : Type*} [Fintype ι]
    {degree : ι → ℕ} {cells : ι → Set (E (m+1))}
    (Ω : TopologicalSpace.Opens (E (m+1))) (U : TopologicalSpace.Opens (FacetBase m))
    (p : matchedLocalPk degree cells) (i j : ι) (hij : i ≠ j)
    (hmeas : ∀ s, MeasurableSet (cells s))
    (hdisj : Pairwise (fun s t => AEDisjoint volume (cells s) (cells t)))
    {δ : ℝ} (hδ : 0 < δ)
    (hminus : C.cylinder (U : Set (FacetBase m)) (-δ) 0 ⊆ cells i)
    (hplus : C.cylinder (U : Set (FacetBase m)) 0 δ ⊆ cells j)
    (hopen : C.cylinder (U : Set (FacetBase m)) (-δ) δ ⊆ (Ω : Set (E (m+1))))
    (hLi : polynomialLaplacian (p.val i).val = 0)
    (hLj : polynomialLaplacian (p.val j).val = 0)
    (htest : ∀ φ : TestFunction Ω ℝ ⊤, smoothMatchedPair (φ : E (m+1) → ℝ) p = 0) :
    ∀ y ∈ U, directional C.normal (p.val i).val (C.point y 0) =
      directional C.normal (p.val j).val (C.point y 0) := by
  let J : FacetBase m → ℝ := fun y => directional C.normal (p.val i).val (C.point y 0)-
      directional C.normal (p.val j).val (C.point y 0)
  have hJ : Continuous J := ((totalDegree_contDiff (directional_totalDegree_mem _ (p.val i).property)).continuous.comp
    (C.point_slice_smooth 0).continuous).sub
    ((totalDegree_contDiff (directional_totalDegree_mem _ (p.val j).property)).continuous.comp
      (C.point_slice_smooth 0).continuous)
  have hzero : ∀ᵐ y ∂(volume : Measure (FacetBase m)), y ∈ (U : Set (FacetBase m)) → J y = 0 := by
    apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hJ.locallyIntegrable (μ := volume)).locallyIntegrableOn (U : Set (FacetBase m)))
    intro ψ hψ hcomp hψU
    let K := tsupport ψ
    let χ : ContDiffBump (0:ℝ) := ⟨δ/4,δ/2,by linarith,by linarith⟩
    let f := C.productTest ψ (χ : ℝ → ℝ)
    have hχ : tsupport (χ : ℝ → ℝ) ⊆ Icc (-δ) δ := by
      rw [χ.tsupport_eq]
      intro t ht
      have hh : |t| ≤ δ/2 := by simpa [Metric.mem_closedBall,Real.dist_eq,χ] using ht
      exact ⟨by linarith [(abs_le.mp hh).1],by linarith [(abs_le.mp hh).2]⟩
    have hfs := C.productTest_support hcomp hχ
    have hF : HasCompactSupport f := (C.cylinder_compact hcomp (-δ) δ).of_isClosed_subset isClosed_closure hfs
    have hf : ContDiff ℝ ∞ f := C.productTest_smooth hψ χ.contDiff
    have hKmono (a b : ℝ) : C.cylinder K a b ⊆ C.cylinder (U : Set (FacetBase m)) a b := by
      rintro x ⟨z,⟨hy,ht⟩,rfl⟩
      exact ⟨z,⟨hψU hy,ht⟩,rfl⟩
    let φ : TestFunction Ω ℝ ⊤ := ⟨f,hf,hF,hfs.trans ((hKmono _ _).trans hopen)⟩
    have hslice (y : FacetBase m) (hy : y ∉ K) (t : ℝ) : f (C.point y t) = 0 := by
      simp [f,image_eq_zero_of_notMem_tsupport hy]
    have htest' := htest φ
    change smoothMatchedPair f p = 0 at htest'
    have he := smoothMatchedPair_eq_two_pieces p f hmeas hdisj i j hij
      (C.cylinder_compact hcomp (-δ) 0).measurableSet (C.cylinder_compact hcomp 0 δ).measurableSet
      ((hKmono _ _).trans hminus) ((hKmono _ _).trans hplus)
      (hfs.trans (by rw [C.cylinder_split hδ.le]))
    rw [he,C.harmonic_cylinder_Green hcomp (neg_nonpos.mpr hδ.le) (p.val i).property hLi hf
      (fun y hy t _ => hslice y hy t),
      C.harmonic_cylinder_Green hcomp hδ.le (p.val j).property hLj hf (fun y hy t _ => hslice y hy t)] at htest'
    have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by dsimp [χ]; positivity))
    have hχend (t : ℝ) (ht : |t| = δ) : χ t = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      rw [χ.tsupport_eq]
      simp [Metric.mem_closedBall,Real.dist_eq,χ,ht,not_le.mpr (by linarith : δ/2 < δ)]
    have hχm : χ (-δ) = 0 := hχend _ (by rw [abs_neg,abs_of_pos hδ])
    have hχp : χ δ = 0 := hχend _ (abs_of_pos hδ)
    simp only [f,productTest_point,hχ0,hχm,hχp,mul_zero,mul_one,sub_zero,zero_sub,integral_neg] at htest'
    have hleft (s : ι) : IntegrableOn (fun y => directional C.normal (p.val s).val (C.point y 0)*ψ y) K volume :=
      (((totalDegree_contDiff (directional_totalDegree_mem _ (p.val s).property)).continuous.comp
        (C.point_slice_smooth 0).continuous).mul hψ.continuous).continuousOn.integrableOn_compact hcomp
    have hI : (∫ y in K,J y*ψ y) = 0 := by
      simp only [J,sub_mul,integral_sub (hleft i) (hleft j)]
      linarith
    have hfull : (∫ y : FacetBase m, J y*ψ y) = 0 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)]
      · exact hI
      · intro y hy; rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
    simpa only [smul_eq_mul,mul_comm] using hfull
  have hae : J =ᵐ[volume.restrict (U : Set (FacetBase m))] 0 :=
    (ae_restrict_iff' U.isOpen.measurableSet).mpr hzero
  intro y hy
  exact sub_eq_zero.mp (continuous_eq_on_closure_of_ae_eq_on_open hJ continuous_const
    U.isOpen hae (subset_closure hy))
end FlatFacetChart

/-- Graph propagation uses an actual full-facet relation, not the
point-incidence relation needed only for energy coercivity. -/
theorem fields_eq_along_connected_facets {ι : Type*} [Fintype ι]
    {degree : ι → ℕ} {cells : ι → Set (E d)} (p : matchedLocalPk degree cells)
    (R : ι → ι → Prop) (hconn : ∀ i j, Relation.ReflTransGen R i j)
    (hfacet : ∀ i j, R i j → (p.val i).val = (p.val j).val) (i : ι) :
    ∀ j, (p.val j).val = (p.val i).val := by
  intro j
  have h := hconn i j
  induction h with
  | refl => rfl
  | tail _ hlast ih => exact (hfacet _ _ hlast).symm.trans ih

end RitzPk
