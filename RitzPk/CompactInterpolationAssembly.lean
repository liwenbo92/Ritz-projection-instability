import RitzPk.CompactInterpolationGeometry
import RitzPk.Polynomial.AffineSubstitution

/-!
# Assembly on the original covered domain

The compactly supported interpolation uses physical polynomials. Their
reference coefficients are recovered by composition with each original
affine chart on its own reference simplex. No off-simplex chart values are
used. The error will yield an H01 representative in the final estimates.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.CompactInterpolation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open Set Metric Filter Completion Completion.Public MeasureTheory
open scoped Classical Topology Distributions

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def interpolant (M : MappedMesh Ω) (k : ℕ) (f : E d → ℝ) (x : E d) : ℝ :=
  if h : ∃ i : Fin M.n, x ∈ (M.T i).cell then (piece M k f h.choose).val x else 0

variable {M : MappedMesh Ω} {k : ℕ} {f : E d → ℝ} {K : Set (E d)} {κ : ℝ}

theorem interpolant_on_cell (hk : 1 ≤ k) (hl : LocalAffine M K κ) (hs : Protected M f K)
    (i : Fin M.n) : EqOn (interpolant M k f) (piece M k f i).val (M.T i).cell := by
  intro x hx
  unfold interpolant
  split_ifs with h
  · exact pieces_agree hk hl hs h.choose i h.choose_spec hx
  · exact (h ⟨i,hx⟩).elim

theorem interpolant_zero_outside (hk : 1 ≤ k) (hs : Protected M f K) :
    EqOn (interpolant M k f) 0 Kᶜ := by
  intro x hx
  unfold interpolant
  split_ifs with h
  · exact piece_zero_outside hk hs h.choose h.choose_spec hx
  · rfl

theorem interpolant_continuous (hk : 1 ≤ k) (hl : LocalAffine M K κ)
    (hs : Protected M f K) (hKΩ : K ⊆ (Ω : Set (E d))) :
    Continuous (interpolant M k f) := by
  let U := ⋃ i : Fin M.n, (M.T i).cell
  have hfinite := locallyFinite_of_finite (fun i : Fin M.n => (M.T i).cell)
  have hU : IsClosed U := hfinite.isClosed_iUnion (fun i => (M.T i).compactCell.isClosed)
  have hcU : ContinuousOn (interpolant M k f) U :=
    hfinite.continuousOn_iUnion (fun i => (M.T i).compactCell.isClosed)
      (fun i => (PolynomialNodal.top_polynomial (piece M k f i).property).continuous.continuousOn.congr
        (interpolant_on_cell hk hl hs i))
  have hcext : ContinuousOn (interpolant M k f) (Ω : Set (E d))ᶜ :=
    continuousOn_const.congr ((interpolant_zero_outside hk hs).mono
      (compl_subset_compl.mpr hKΩ))
  have hcover : U ∪ (Ω : Set (E d))ᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ (Ω : Set (E d))
    · obtain ⟨i,hi⟩ := IntrinsicHost.cell_through_point M hx
      exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)
    · exact Or.inr hx
  rw [← continuousOn_univ,← hcover,
    continuousOn_union_iff_of_isClosed hU Ω.isOpen.isClosed_compl]
  exact ⟨hcU,hcext⟩

theorem error_zero_outside (hk : 1 ≤ k) (hs : Protected M f K)
    (hfK : tsupport f ⊆ K) : EqOn (f - interpolant M k f) 0 Kᶜ := by
  intro x hx
  have hf₀ : f x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hfK h))
  rw [Pi.sub_apply,interpolant_zero_outside hk hs hx,hf₀,Pi.zero_apply,sub_self]

theorem error_tsupport_subset (hk : 1 ≤ k) (hs : Protected M f K)
    (hfK : tsupport f ⊆ K) (hK : IsClosed K) : tsupport (f - interpolant M k f) ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hxK
  exact hx (error_zero_outside hk hs hfK hxK)

/-- Recover genuine reference Pk coefficients on every cell of the
original mapped mesh, with zero coefficients on nonaffine cells. -/
theorem mapped_membership (hk : 1 ≤ k) (hl : LocalAffine M K κ) (hs : Protected M f K)
    {v : H01 Ω} (hv : (H01_value Ω v : E d → ℝ) =ᵐ[volume] interpolant M k f) :
    v ∈ (M.pkStage k).V := by
  apply (mem_fullMappedP_iff Ω (fun _ : Fin M.n => k) M.T v).mpr
  intro i
  by_cases ha : M.WholeMapAffine i
  · let e := AvailableHost.chartEquiv M i ha
    have hp := totalDegree_comp_affine (piece M k f i).property e.toAffineMap
    obtain ⟨c,hc⟩ := (mem_totalDegreeSpace_iff _).mp hp
    refine ⟨c,(hv.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_⟩
    apply (ae_restrict_iff' (M.T i).compactCell.measurableSet).mpr
    exact Eventually.of_forall (fun x hx => by
      rw [interpolant_on_cell hk hl hs i hx]
      change (piece M k f i).val x = evalPolynomial c ((M.T i).inverse x)
      rw [hc]
      change (piece M k f i).val x = (piece M k f i).val (e ((M.T i).inverse x))
      rw [← AvailableHost.chartEquiv_forward M i ha ((M.T i).mapsInverse hx),
        (M.T i).rightInverse hx])
  · refine ⟨0,(hv.filter_mono (ae_mono Measure.restrict_le_self)).trans ?_⟩
    apply (ae_restrict_iff' (M.T i).compactCell.measurableSet).mpr
    exact Eventually.of_forall (fun x hx => by
      rw [interpolant_on_cell hk hl hs i hx,piece_nonaffine M k f i ha]
      simp [MappedCell.physicalPolynomial,evalPolynomial])

end RitzPk.CompactInterpolation
