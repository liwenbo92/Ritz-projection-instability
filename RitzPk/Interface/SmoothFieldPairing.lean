import RitzPk.Geometry.PhysicalSimilarity
import RitzPk.Geometry.CanonicalDualSobolev

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Distributions ENNReal

variable {d : ℕ} {ι : Type*} [Fintype ι]
variable {degree : ι → ℕ} {cells : ι → Set (E d)}

def smoothMatchedPair (φ : E d → ℝ) (p : matchedLocalPk degree cells) : ℝ :=
  ∑ i, ∫ x in cells i, inner ℝ (gradient φ x) (gradient (p.val i).val x)

/-- The arbitrary smooth test and actual H01 field have their true mixed
pairing on the cell union. No polynomial representation for the test is
postulated. -/
theorem smoothMatchedPair_eq_setIntegral (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (z : H01 Ω)
    (hc : ∀ i, IsCompact (cells i)) (hconv : ∀ i, Convex ℝ (cells i))
    (hdisjoint : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
    (p : matchedLocalPk degree cells)
    (hp : ∀ i, H01_value Ω z =ᵐ[volume.restrict (cells i)] (p.val i).val) :
    smoothMatchedPair (φ : E d → ℝ) p =
      ∫ x in ⋃ i, cells i,
        inner ℝ (H01_gradient Ω (H01_test Ω φ) x) (H01_gradient Ω z x) := by
  rw [integral_iUnion_ae
    (fun i => (hc i).isClosed.measurableSet.nullMeasurableSet) hdisjoint
    (gradientL2_inner_integrableOn (H01_gradient Ω (H01_test Ω φ)) (H01_gradient Ω z) _),
    tsum_fintype]
  unfold smoothMatchedPair
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨a,ha⟩ := (mem_totalDegreeSpace_iff (p.val i).val).mp (p.val i).property
  have hg := H01_gradient_eq_polynomialGradient_on_convex Ω z (cells i) (hconv i) a
    (by rw [ha]; exact hp i)
  rw [ha] at hg
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (testPairLinear_gradient_ae Ω φ),hg] with x hφ hx
  change H01_gradient Ω (H01_test Ω φ) x = gradient (φ : E d → ℝ) x at hφ
  rw [hφ,hx]

/-- Exact localization on any actual polynomial patch containing the
smooth test's support. The surrounding H01 domain may be much larger. -/
theorem smoothMatchedPair_eq_dirichlet (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (z : H01 Ω)
    (hc : ∀ i, IsCompact (cells i)) (hconv : ∀ i, Convex ℝ (cells i))
    (hdisjoint : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
    (p : matchedLocalPk degree cells)
    (hp : ∀ i, H01_value Ω z =ᵐ[volume.restrict (cells i)] (p.val i).val)
    (hsupport : tsupport (φ : E d → ℝ) ⊆ ⋃ i, cells i) :
    smoothMatchedPair (φ : E d → ℝ) p = H01_dirichlet Ω (H01_test Ω φ) z := by
  rw [smoothMatchedPair_eq_setIntegral Ω φ z hc hconv hdisjoint p hp,
    H01_dirichlet_eq_integral]
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [testPairLinear_gradient_ae Ω φ] with x hx houtside
  change H01_gradient Ω (H01_test Ω φ) x = gradient (φ : E d → ℝ) x at hx
  rw [hx]
  have hnot : x ∉ tsupport (φ : E d → ℝ) := fun h => houtside (hsupport h)
  simp only [gradient,fderiv_of_notMem_tsupport ℝ hnot,map_zero,inner_zero_left]

/-- Two fields agreeing as polynomials on the support patch give the
same actual H01 test pairing even if they differ elsewhere. -/
theorem H01_test_pairing_eq_of_cellRepresentatives (Ω : TopologicalSpace.Opens (E d))
    (φ : TestFunction Ω ℝ ⊤) (z w : H01 Ω)
    (hc : ∀ i, IsCompact (cells i)) (hconv : ∀ i, Convex ℝ (cells i))
    (hdisjoint : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
    (p : matchedLocalPk degree cells)
    (hz : ∀ i, H01_value Ω z =ᵐ[volume.restrict (cells i)] (p.val i).val)
    (hw : ∀ i, H01_value Ω w =ᵐ[volume.restrict (cells i)] (p.val i).val)
    (hsupport : tsupport (φ : E d → ℝ) ⊆ ⋃ i, cells i) :
    H01_dirichlet Ω (H01_test Ω φ) z = H01_dirichlet Ω (H01_test Ω φ) w :=
  (smoothMatchedPair_eq_dirichlet Ω φ z hc hconv hdisjoint p hz hsupport).symm.trans
    (smoothMatchedPair_eq_dirichlet Ω φ w hc hconv hdisjoint p hw hsupport)

/-- Mixed energy scaling for a smooth source and a complete free field.
This uses the arbitrary-gradient similarity theorem, including rotations
and reflections, and makes no constant-gradient P1 reduction. -/
theorem smoothMatchedPair_similarity (hd : 2 ≤ d)
    (e : E d ≃ₗᵢ[ℝ] E d) (c : E d) {r : ℝ} (hr : 0 < r)
    (hc : ∀ i, IsCompact (cells i)) {φ : E d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (p : matchedLocalPk degree cells) :
    smoothMatchedPair (similarityTransport e c r φ)
      (similarityMatchedEquiv e c hr.ne' degree cells p) =
        r^(d-2)*smoothMatchedPair φ p := by
  unfold smoothMatchedPair
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact similarityTransport_cell_energy hd e c hr (hc i) hφ
    ((totalDegree_contDiff (p.val i).property).of_le (by simp))

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)
variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

/-- The concrete completed full-field realization, now paired with an
arbitrary actual smooth source rather than another finite element. -/
theorem completedSobolevEquiv_testPairing (n k : ℕ)
    (φ : TestFunction G.outer ℝ ⊤) (p : G.completedOuterZero n k) :
    H01_dirichlet G.outer (H01_test G.outer φ)
      ((G.completedSobolevEquiv hconv hactual n k).symm p : H01 G.outer) =
        smoothMatchedPair (φ : E d → ℝ) p.val := by
  apply (smoothMatchedPair_eq_dirichlet G.outer φ _
    (simplicialTopCellHull_isCompact (G.completedMesh n).complex)
    (fun _ => convex_convexHull ℝ _) (G.completedCells_aeDisjoint n) p.val ?_ ?_).symm
  · intro s
    filter_upwards [ae_restrict_of_ae
      (G.completedSobolevEquiv_symm_value hconv hactual n k p),
      ae_restrict_mem (simplicialTopCellHull_measurableSet (G.completedMesh n).complex s)]
        with x hx hxs
    exact hx.trans (gluedPk_on_cell p.val s hxs)
  · rw [G.completedCells_union n]
    exact φ.tsupport_subset.trans subset_closure

end PhysicalFrameGeometry
end RitzPk
