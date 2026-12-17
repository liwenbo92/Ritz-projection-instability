import RitzPk.Certificates.FrameObservation

noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Distributions ENNReal

variable {d : ℕ} {ι : Type*} [Fintype ι]
variable {degree : ι → ℕ} {cells : ι → Set (E d)}

/-- Exact single-cell localization of the literal mixed cell sum.
Only the smooth test is localized.  The free field is arbitrary and has
no zero boundary or flux hypothesis. -/
theorem smoothMatchedPair_eq_single_polynomial_test
    (U : TopologicalSpace.Opens (E d)) (φ : TestFunction U ℝ ⊤)
    (hmeas : ∀ i, MeasurableSet (cells i))
    (hdisjoint : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
    (p : matchedLocalPk degree cells) (i : ι)
    (hsupport : tsupport (φ : E d → ℝ) ⊆ cells i) :
    smoothMatchedPair (φ : E d → ℝ) p =
      ∫ x : E d, inner ℝ (gradient (p.val i).val x)
        (gradient (φ : E d → ℝ) x) := by
  classical
  unfold smoothMatchedPair
  rw [Finset.sum_eq_single i]
  · calc
      (∫ x in cells i, inner ℝ (gradient (φ : E d → ℝ) x)
          (gradient (p.val i).val x)) =
          ∫ x : E d, inner ℝ (gradient (φ : E d → ℝ) x)
            (gradient (p.val i).val x) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hnot : x ∉ tsupport (φ : E d → ℝ) := fun h => hx (hsupport h)
        simp only [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero,
          inner_zero_left]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with x
        exact real_inner_comm _ _
  · intro j hj hji
    have hnull : volume (cells i ∩ cells j) = 0 := hdisjoint (Ne.symm hji)
    have hae : ∀ᵐ x ∂volume, x ∉ cells i ∩ cells j := by
      rw [ae_iff]
      simpa only [not_not] using! hnull
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (hmeas j)] with x hx hxj
    have hnot : x ∉ tsupport (φ : E d → ℝ) :=
      fun h => hx ⟨hsupport h, hxj⟩
    simp only [gradient, fderiv_of_notMem_tsupport ℝ hnot, map_zero,
      inner_zero_left, Pi.zero_apply]
  · simp

/-- A nonharmonic polynomial cell produces its detector inside any
specified nonempty actual open subset of that cell.  The resulting test
is also a test on the requested surrounding open set, with its literal
support and normalization preserved. -/
theorem exists_unit_matched_detector_of_nonharmonic_cell
    (Ω U : TopologicalSpace.Opens (E d)) (hUΩ : U ≤ Ω)
    (hne : (U : Set (E d)).Nonempty)
    (hmeas : ∀ i, MeasurableSet (cells i))
    (hdisjoint : Pairwise (fun i j => AEDisjoint volume (cells i) (cells j)))
    (p : matchedLocalPk degree cells) (i : ι)
    (hUcell : (U : Set (E d)) ⊆ cells i)
    (hnot : polynomialLaplacian (p.val i).val ≠ 0) :
    ∃ ψ : TestFunction Ω ℝ ⊤,
      tsupport (ψ : E d → ℝ) ⊆ (U : Set (E d)) ∧
      (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧ (∃ x, ψ x = 1) ∧
      smoothMatchedPair (ψ : E d → ℝ) p ≠ 0 := by
  obtain ⟨φ, hφ, hmax, hnz⟩ := exists_unit_polynomial_detector
    (p.val i).property U hne hnot
  let ψ : TestFunction Ω ℝ ⊤ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hUΩ⟩
  refine ⟨ψ, φ.tsupport_subset, hφ, hmax, ?_⟩
  change smoothMatchedPair (φ : E d → ℝ) p ≠ 0
  rw [smoothMatchedPair_eq_single_polynomial_test U φ hmeas hdisjoint p i
    (φ.tsupport_subset.trans hUcell)]
  exact hnz

namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d)

/-- Full physical-frame field, actual full-dimensional cell, and actual
frame support.  All geometric leaves in this specialization are supplied
by the literal boundary-fitted simplicial mesh. -/
theorem exists_unit_frame_detector_of_nonharmonic_cell
    (k : ℕ) (p : G.Fields k) (s : G.Cell)
    (hnot : polynomialLaplacian (p.val s).val ≠ 0) :
    ∃ φ : TestFunction G.frame ℝ ⊤,
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ (∃ x, φ x = 1) ∧
      smoothMatchedPair (φ : E d → ℝ) p ≠ 0 := by
  let U : TopologicalSpace.Opens (E d) := ⟨interior (G.cells s), isOpen_interior⟩
  obtain ⟨φ, hsupp, hφ, hmax, hnz⟩ :=
    exists_unit_matched_detector_of_nonharmonic_cell G.frame U
      (G.frameMesh.interior_fit s)
      (topCellInterior_nonempty G.frameMesh.complex s)
      (simplicialTopCellHull_measurableSet G.frameMesh.complex)
      (boundaryFittedTopCells_aeDisjoint G.frameMesh) p s interior_subset hnot
  exact ⟨φ, hφ, hmax, hnz⟩

/-- Annihilation of all smooth frame tests forces every actual cell
polynomial to be harmonic.  This theorem makes no claim yet about the
normal traces or equality of different cell polynomials. -/
theorem frame_cell_harmonic_of_all_smooth_tests
    (k : ℕ) (p : G.Fields k)
    (htest : ∀ φ : TestFunction G.frame ℝ ⊤,
      smoothMatchedPair (φ : E d → ℝ) p = 0) :
    ∀ s : G.Cell, polynomialLaplacian (p.val s).val = 0 := by
  intro s
  by_contra hnot
  obtain ⟨φ, hφ, hmax, hnz⟩ := G.exists_unit_frame_detector_of_nonharmonic_cell k p s hnot
  exact hnz (htest φ)

variable (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
variable (S : (G.meshResponseFrame g k hk).FixedResponse)

/-- The actual stationary frame lift is detected when one of its
literal polynomial cells has a nonzero Laplacian.  The lift is not
replaced by a trace quotient or a collection of selected response rows. -/
theorem stationary_frame_detector_of_nonharmonic_cell
    (x : G.Trace g k) (s : G.Cell)
    (hnot : polynomialLaplacian
      ((G.stationaryFrameLinear g k hk S x).val s).val ≠ 0) :
    ∃ φ : TestFunction G.parent ℝ ⊤,
      tsupport (φ : E d → ℝ) ⊆ (G.frame : Set (E d)) ∧
      (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ (∃ y, φ y = 1) ∧
      G.frameObservation g k hk S φ x ≠ 0 := by
  obtain ⟨φ, hφ, hmax, hnz⟩ := G.exists_unit_frame_detector_of_nonharmonic_cell
    k (G.stationaryFrameLinear g k hk S x) s hnot
  exact ⟨G.frameTestInParent φ, φ.tsupport_subset, hφ, hmax, hnz⟩

theorem stationary_frame_pair_detector_of_nonharmonic_cell
    (x y : G.Trace g k)
    (hnot : (∃ s : G.Cell, polynomialLaplacian
      ((G.stationaryFrameLinear g k hk S x).val s).val ≠ 0) ∨
      (∃ s : G.Cell, polynomialLaplacian
      ((G.stationaryFrameLinear g k hk S y).val s).val ≠ 0)) :
    ∃ φ : TestFunction G.parent ℝ ⊤,
      tsupport (φ : E d → ℝ) ⊆ (G.frame : Set (E d)) ∧
      (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧ (∃ z, φ z = 1) ∧
      0 < (G.frameObservation g k hk S φ x)^2 +
        (G.frameObservation g k hk S φ y)^2 := by
  rcases hnot with ⟨s, hs⟩ | ⟨s, hs⟩
  · obtain ⟨φ, hφ, hmax, hnz⟩ := G.exists_unit_frame_detector_of_nonharmonic_cell
      k (G.stationaryFrameLinear g k hk S x) s hs
    apply G.normalized_frame_detector_of_observation g k hk S x y φ
    intro hz
    exact hnz (congrArg Prod.fst hz)
  · obtain ⟨φ, hφ, hmax, hnz⟩ := G.exists_unit_frame_detector_of_nonharmonic_cell
      k (G.stationaryFrameLinear g k hk S y) s hs
    apply G.normalized_frame_detector_of_observation g k hk S x y φ
    intro hz
    exact hnz (congrArg Prod.snd hz)

end PhysicalFrameGeometry
end RitzPk
