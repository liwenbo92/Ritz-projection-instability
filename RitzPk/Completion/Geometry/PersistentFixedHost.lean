import RitzPk.Completion.Geometry.PersistentScaledAffine

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open SuppliedNormalized SuppliedFamily
open scoped Classical ENNReal

variable {d : ℕ} {D Q : TopologicalSpace.Opens (E d)}

/-- Both affine scale factors cancel the physical normalization. -/
theorem normalizedRaw_biLipschitz (T : MappedCell d) {L0 C δ : ℝ}
    (hT : ClosedCellBiLipschitz T L0) (hC : 0<C) (hδ : 0<δ)
    (e : E d≃ᵃ[ℝ]E d)
    (he : ∀x y,(δ/C)*dist x y≤dist (e x) (e y) ∧
      dist (e x) (e y)≤(δ*C)*dist x y) :
    ClosedCellBiLipschitz (normalizedByReference T e δ hδ) (L0*C) := by
  refine ⟨mul_pos hT.1 hC,?_⟩
  intro x hx y hy
  have hxold := (Host.reparametrizeCell_parent T e).1.mapsTo hx
  have hyold := (Host.reparametrizeCell_parent T e).1.mapsTo hy
  have hb := hT.2 _ hxold _ hyold
  simp only [normalizedByReference_distance]
  constructor
  · calc
      dist x y/(L0*C)=δ⁻¹*((δ/C)*dist x y/L0) := by
        field_simp [hT.1.ne',hC.ne',hδ.ne'] <;> ring
      _≤δ⁻¹*(dist (e x) (e y)/L0) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (he x y).1 hT.1.le) (inv_pos.mpr hδ).le
      _≤_ := mul_le_mul_of_nonneg_left hb.1 (inv_pos.mpr hδ).le
  · calc
      _≤δ⁻¹*(L0*dist (e x) (e y)) := mul_le_mul_of_nonneg_left hb.2 (inv_pos.mpr hδ).le
      _≤δ⁻¹*(L0*((δ*C)*dist x y)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (he x y).2 hT.1.le) (inv_pos.mpr hδ).le
      _=(L0*C)*dist x y := by field_simp [hδ.ne'] <;> ring

section Host
variable (R : FixedRealization D) (host : Fin R.mesh.n)
  (q : AffineBasis (Fin (d+1)) ℝ (E d))
  (Q : TopologicalSpace.Opens (E d)) (B : BoundaryFittedMesh Q)
  (hQ : (Q:Set (E d))=interior (affineBasisHull q))
  {L0 C δ : ℝ} (hT : ClosedCellBiLipschitz (R.mesh.T host) L0)
  (hC : 0<C) (hδ : 0<δ) (e : E d≃ᵃ[ℝ]E d)
  (href : e '' affineBasisHull q=(R.mesh.T host).refCell)
  (he : ∀x y,(δ/C)*dist x y≤dist (e x) (e y) ∧
    dist (e x) (e y)≤(δ*C)*dist x y)

/-- The actual fixed-template normalized host, with the original chart
and an explicit similarity normalization at its true reference scale. -/
def rawNormalizedHost : OuterHostClass Q B (max 1 (L0*C)) := by
  let T := normalizedByReference (R.mesh.T host) e δ hδ
  have hRef : T.refCell=affineBasisHull q := by
    change e.symm '' (R.mesh.T host).refCell=affineBasisHull q
    rw [←href,image_image]
    simp only [AffineEquiv.symm_apply_apply,image_id']
  have hF := normalizedByReference_mapsInterior (R.mesh.T host) e hδ
    (FixedChart.maps_referenceInterior R.mesh R.faceToFace R.boundaryFitted host)
  have hLip := normalizedRaw_biLipschitz (R.mesh.T host) hT hC hδ e he
  let H : NormalizedHost d := {
    U := ⟨interior T.cell,isOpen_interior⟩
    refDomain := Q
    referenceMesh := B
    chart := T
    refVertices := q
    refIndependent := q.ind
    refSimplex := hRef
    refEq := hRef.trans (referenceDomain_closure q Q hQ).symm
    physEq := (normalizedByReference_regular (R.mesh.T host) e hδ
      (original_cell_regular R host)).symm
    L := max 1 (L0*C)
    Lpos := zero_lt_one.trans_le (le_max_left _ _)
    biLip := by
      intro x hx y hy
      exact ⟨(div_le_div_of_nonneg_left dist_nonneg (mul_pos hT.1 hC)
          (le_max_right 1 (L0*C))).trans (hLip.2 x hx y hy).1,
        (hLip.2 x hx y hy).2.trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 (L0*C)) dist_nonneg)⟩ }
  exact {
    host := H
    sameReference := rfl
    sameBoundaryMesh := HEq.rfl
    referenceInterior := by rw [hRef]; exact hQ
    physicalInterior := rfl
    mapsInterior := hF
    metricBound := le_rfl }

@[simp] theorem rawNormalizedHost_chart :
    (rawNormalizedHost R host q Q B hQ hT hC hδ e href he).host.chart=
      normalizedByReference (R.mesh.T host) e δ hδ := rfl

@[simp] theorem rawNormalizedHost_reference :
    e '' (rawNormalizedHost R host q Q B hQ hT hC hδ e href he).host.chart.refCell=
      (R.mesh.T host).refCell := normalizedByReference_reference _ _ hδ

@[simp] theorem rawNormalizedHost_forward (x : E d) :
    (R.mesh.T host).forward (e x)=SuppliedSimilarity.map 0 δ
      ((rawNormalizedHost R host q Q B hQ hT hC hδ e href he).host.chart.forward x) :=
  (normalizedByReference_forward _ _ hδ x).symm

@[simp] theorem rawNormalizedHost_cell :
    SuppliedSimilarity.map 0 δ ''
      (rawNormalizedHost R host q Q B hQ hT hC hδ e href he).host.chart.cell=
        (R.mesh.T host).cell := normalizedByReference_cell _ _ hδ

@[simp] theorem rawNormalizedHost_interior :
    SuppliedSimilarity.map 0 δ ''
      ((rawNormalizedHost R host q Q B hQ hT hC hδ e href he).host.U:Set (E d))=
        interior (R.mesh.T host).cell := normalizedByReference_interior _ _ hδ

end Host

end RitzPk.Completion.Geometry.PersistentFixed
