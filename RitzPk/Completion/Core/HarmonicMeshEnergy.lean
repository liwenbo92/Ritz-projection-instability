import RitzPk.Analysis.WeakHarmonicPolynomial
import RitzPk.Geometry.CanonicalDualSobolev

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators ENNReal Distributions

variable {d k : ℕ}

theorem polynomialGradient_memLp_restrict
    (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (P : totalDegreeSpace d k) :
    MemLp (gradient P.val) 2 (volume.restrict (Ω : Set (E d))) := by
  letI : IsFiniteMeasure (volume.restrict (Ω : Set (E d))) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
    (polynomialGradient_continuous P.property).continuousOn
  apply MemLp.of_bound (polynomialGradient_continuous P.property).aestronglyMeasurable C
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  exact hC x (subset_closure hx)

/-- The cutoff here is the measurable indicator of the testing domain;
it is used only for the L2 functional, never as a differentiable field. -/
def boundedPolynomialGradient
    (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (P : totalDegreeSpace d k) : GradientL2 d :=
  ((memLp_indicator_iff_restrict Ω.isOpen.measurableSet).mpr
    (polynomialGradient_memLp_restrict Ω hΩ P)).toLp
      ((Ω : Set (E d)).indicator (gradient P.val))

theorem boundedPolynomialGradient_ae
    (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (P : totalDegreeSpace d k) :
    (boundedPolynomialGradient Ω hΩ P : E d → E d) =ᵐ[volume]
      (Ω : Set (E d)).indicator (gradient P.val) := MemLp.coeFn_toLp _

/-- The genuine H01 testing identity, without requiring the harmonic
polynomial itself to have zero boundary trace or compact support. -/
theorem harmonicPolynomial_H01_pairing_zero
    (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (P : totalDegreeSpace d k) (hP : polynomialLaplacian P.val = 0)
    (u : H01 Ω) :
    (∫ x : E d, inner ℝ (gradient P.val x) (H01_gradient Ω u x)) = 0 := by
  let G := boundedPolynomialGradient Ω hΩ P
  have hclosed : IsClosed {q : GraphL2 d | inner ℝ G q.2 = 0} :=
    isClosed_eq (continuous_const.inner continuous_snd) continuous_const
  have hrange : Set.range (testPairLinear Ω) ⊆
      {q : GraphL2 d | inner ℝ G q.2 = 0} := by
    rintro q ⟨φ,rfl⟩
    change (∫ x : E d, inner ℝ (G x) ((testPairLinear Ω φ).2 x)) = 0
    calc
      _ = ∫ x : E d, inner ℝ (gradient P.val x) (gradient (φ : E d → ℝ) x) := by
        apply integral_congr_ae
        filter_upwards [boundedPolynomialGradient_ae Ω hΩ P,
          testPairLinear_gradient_ae Ω φ] with x hx hφ
        rw [hφ]
        by_cases hxΩ : x ∈ (Ω : Set (E d))
        · rw [hx,indicator_of_mem hxΩ]
        · have hn : x ∉ tsupport (φ : E d → ℝ) :=
            fun h => hxΩ (φ.tsupport_subset h)
          simp only [gradient,fderiv_of_notMem_tsupport ℝ hn,map_zero,inner_zero_right]
      _ = 0 := weaklyHarmonic_of_basisLaplacian_eq_zero _ P.property Ω hP φ
  have hz : inner ℝ G (H01_gradient Ω u) = 0 :=
    (hclosed.closure_subset_iff.mpr hrange) u.property
  change (∫ x : E d, inner ℝ (G x) (H01_gradient Ω u x)) = 0 at hz
  rw [← hz]
  apply integral_congr_ae
  filter_upwards [boundedPolynomialGradient_ae Ω hΩ P,
    (H01_zero_outside Ω u.property).2] with x hx hu
  by_cases hxΩ : x ∈ (Ω : Set (E d))
  · rw [hx,indicator_of_mem hxΩ]
  · have hzero : H01_gradient Ω u x = 0 := hu hxΩ
    rw [hzero,inner_zero_right,inner_zero_right]

section Mesh
variable {ι : Type*} [Fintype ι]
variable (cells : ι → Set (E d))

/-- Literal restriction of one ambient polynomial to every complete cell. -/
def globalPolynomialMatched : totalDegreeSpace d k →ₗ[ℝ]
    matchedLocalPk (fun _ : ι => k) cells where
  toFun P := ⟨fun _ => P,by intro i j x hi hj; rfl⟩
  map_add' P Q := rfl
  map_smul' r P := rfl

variable (Ω Q : TopologicalSpace.Opens (E d))
  (hΩ : Bornology.IsBounded (Ω : Set (E d)))
  (hc : ∀ i, IsCompact (cells i)) (hconv : ∀ i, Convex ℝ (cells i))
  (hdisjoint : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
  (hcover : (Q : Set (E d)) ⊆ ⋃ i, cells i)
  (hinside : (⋃ i, cells i) ⊆ (Ω : Set (E d)))

include hΩ hc hconv hdisjoint hcover hinside in
/-- The zero condition is on every point of every cell outside the
actual open patch. It therefore keeps internal slit boundaries as well. -/
theorem harmonicMatched_pairing_zero
    (P : totalDegreeSpace d k) (hP : polynomialLaplacian P.val = 0)
    (q : matchedLocalPk (fun _ : ι => k) cells)
    (hq : ∀ i x, x ∈ cells i → x ∉ (Q : Set (E d)) → (q.val i).val x = 0) :
    matchedEnergy (globalPolynomialMatched cells P) q = 0 := by
  obtain ⟨u,hu,hout⟩ := exists_ambient_H01_of_boundaryZeroMatchedPk hc Ω Q hcover hinside q hq
  let G := boundedPolynomialGradient Ω hΩ P
  have hvalue (i : ι) : H01_value Ω u =ᵐ[volume.restrict (cells i)] (q.val i).val := by
    filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem (hc i).isClosed.measurableSet] with x hx hi
    exact hx.trans (gluedPk_on_cell q i hi)
  have hgrad (i : ι) : H01_gradient Ω u =ᵐ[volume.restrict (cells i)] gradient (q.val i).val := by
    obtain ⟨a,ha⟩ := (mem_totalDegreeSpace_iff (q.val i).val).mp (q.val i).property
    have h := H01_gradient_eq_polynomialGradient_on_convex Ω u (cells i) (hconv i) a
      (by rw [ha]; exact hvalue i)
    simpa only [ha] using h
  have henergy : matchedEnergy (globalPolynomialMatched cells P) q =
      ∫ x in ⋃ i, cells i, inner ℝ (G x) (H01_gradient Ω u x) := by
    rw [integral_iUnion_ae (fun i => (hc i).isClosed.measurableSet.nullMeasurableSet)
      hdisjoint (gradientL2_inner_integrableOn G (H01_gradient Ω u) _),tsum_fintype]
    unfold matchedEnergy
    apply Finset.sum_congr rfl
    intro i hi
    apply integral_congr_ae
    filter_upwards [hgrad i,ae_restrict_of_ae (boundedPolynomialGradient_ae Ω hΩ P),
      ae_restrict_mem (hc i).isClosed.measurableSet] with x hx hG hxi
    have hxΩ := hinside (mem_iUnion.mpr ⟨i,hxi⟩)
    rw [hx,hG,indicator_of_mem hxΩ] <;> rfl
  rw [henergy]
  have hunion : (∫ x in ⋃ i, cells i, inner ℝ (G x) (H01_gradient Ω u x)) =
      ∫ x : E d, inner ℝ (G x) (H01_gradient Ω u x) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hout] with x hx hn
    rw [hx hn,inner_zero_right]
  rw [hunion]
  have he : (∫ x : E d, inner ℝ (G x) (H01_gradient Ω u x)) =
      ∫ x : E d, inner ℝ (gradient P.val x) (H01_gradient Ω u x) := by
    apply integral_congr_ae
    filter_upwards [boundedPolynomialGradient_ae Ω hΩ P,
      (H01_zero_outside Ω u.property).2] with x hx hz
    by_cases hxΩ : x ∈ (Ω : Set (E d))
    · rw [hx,indicator_of_mem hxΩ]
    · have hzero : H01_gradient Ω u x = 0 := hz hxΩ
      rw [hzero,inner_zero_right,inner_zero_right]
  rw [he]
  exact harmonicPolynomial_H01_pairing_zero Ω hΩ P hP u

include hΩ hc hconv hdisjoint hcover hinside in
/-- Zero energy plus actual zero exterior trace kills every polynomial
coefficient. No cell-incidence shortcut for H01 membership is used. -/
theorem boundaryZeroMatched_eq_zero_of_energy_zero (hd : 2 ≤ d)
    (hne : ∀ i, (interior (cells i)).Nonempty)
    (q : matchedLocalPk (fun _ : ι => k) cells)
    (hq : ∀ i x, x ∈ cells i → x ∉ (Q : Set (E d)) → (q.val i).val x = 0)
    (he : matchedEnergy q q = 0) : q = 0 := by
  obtain ⟨u,hu,hout⟩ := exists_ambient_H01_of_boundaryZeroMatchedPk hc Ω Q hcover hinside q hq
  have hvalue (i : ι) : H01_value Ω u =ᵐ[volume.restrict (cells i)] (q.val i).val := by
    filter_upwards [ae_restrict_of_ae hu,ae_restrict_mem (hc i).isClosed.measurableSet] with x hx hi
    exact hx.trans (gluedPk_on_cell q i hi)
  have hzero : u = 0 := (H01_dirichlet_self_eq_zero_iff hd Ω hΩ u).mp (by
    rw [← matchedEnergy_eq_dirichlet_of_supported Ω u u hc hconv hdisjoint q q hvalue hvalue hout]
    exact he)
  apply Subtype.ext
  funext i
  apply Subtype.ext
  apply totalDegree_eq_of_ae_eq_on_cell (q.val i).property
    (show (0 : E d → ℝ) ∈ totalDegreeSpace d k from (totalDegreeSpace d k).zero_mem)
    (hc i).isClosed.measurableSet (hne i)
  have hz : (H01_value Ω u : E d → ℝ) =ᵐ[volume] 0 := by
    rw [hzero,map_zero]
    exact Lp.coeFn_zero _ _ _
  exact (hvalue i).symm.trans (ae_restrict_of_ae hz)

end Mesh
end RitzPk.Completion
