import RitzPk.Completion.Geometry.PrismProxyLinearization

/-!
# Small C¹ errors pass through the nodal map

Subtract a different affine comparison on each reference simplex.
Apply the scalar physical nodal stability estimate to a normalized
projection of the remaining error. The extension used in this step
depends on the pair being tested and does not enter the secant.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PrismProxy
open RitzMain.Analysis.Sobolev Set Metric InnerProductSpace CompatibleNodal
open scoped NNReal

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- Exact cancellation of the affine comparison under interpolation. -/
theorem scalar_identity (M : MappedMesh D) (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) (A : E d →ᵃ[ℝ] E d) (φ : E d →L[ℝ] ℝ) (f : E d → ℝ)
    (he : EqOn (fun x => φ (x - A ((M.T i).inverse x))) f (M.T i).cell) :
    ∀ x ∈ (M.T i).cell, φ (Prism.residual M x) = piece M f i x - f x := by
  let B := φ.toLinearMap.toAffineMap.comp (Prism.referenceSecant M i - A)
  have heq : EqOn B (referencePiece M f i) (M.T i).refCell := by
    rw [M.refSimplex i]
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨v,rfl⟩
    rw [referencePiece_vertex,← he (physicalVertex_mem M i v)]
    change φ (Prism.referenceSecant M i (M.vertices i v) - A (M.vertices i v)) =
      φ (physicalVertex M i v - A ((M.T i).inverse ((M.T i).forward (M.vertices i v))))
    rw [Prism.referenceSecant_vertex,(M.T i).leftInverse (reference_vertex_mem M i v)]
  intro x hx
  have hB : φ (Prism.assembled M x - A ((M.T i).inverse x)) = piece M f i x := by
    rw [Prism.assembled_on_cell M hf hc i hx]
    exact heq ((M.T i).mapsInverse hx)
  have hA : φ (x - A ((M.T i).inverse x)) = f x := he hx
  unfold Prism.residual
  rw [← hB,← hA,← map_sub,sub_sub_sub_cancel_right]

/-- A norming functional scaled by the reciprocal of the desired
physical tolerance. Positivity is only needed in the nonzero case. -/
theorem norming_projection {η : ℝ} (hη : 0 < η) {v : E d} (hv : v ≠ 0) :
    ∃ φ : E d →L[ℝ] ℝ, η * φ v = ‖v‖ ∧
      ∀ x y, η * dist (φ x) (φ y) ≤ dist x y := by
  let w := (η * ‖v‖)⁻¹ • v
  have hn := norm_pos_iff.mpr hv
  have hw : η * ‖w‖ = 1 := by
    rw [show w = (η * ‖v‖)⁻¹ • v from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    field_simp [hn.ne',hη.ne'] <;> ring
  refine ⟨innerSL ℝ w,?_,?_⟩
  · simp only [w,innerSL_apply_apply,real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [hn.ne',hη.ne'] <;> ring
  intro x y
  rw [Real.dist_eq,← map_sub,innerSL_apply_apply,dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w (x-y)) hη.le).trans_eq
    (by rw [← mul_assoc,hw,one_mul])

/-- The shape constant for *physical* cells enters only through the
scalar nodal estimate. -/
theorem nodal_bound (M : MappedMesh D) (hf : M.FaceToFace) (hc : M.CompatibleMaps)
    (i : Fin M.n) {K η : ℝ≥0} (hη : 0 < η)
    (hK : ∀ f : E d → ℝ, LipschitzWith 1 f → LipschitzOnWith K (piece M f i) (M.T i).cell)
    (A : E d →ᵃ[ℝ] E d)
    (hA : LipschitzOnWith η (fun x => x - A ((M.T i).inverse x)) (M.T i).cell) :
    LipschitzOnWith (η * (K + 1)) (Prism.residual M) (M.T i).cell := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  let r := Prism.residual M
  by_cases hv : r x - r y = 0
  · change dist (r x) (r y) ≤ _
    rw [dist_eq_norm,hv,norm_zero]
    positivity
  have hη' : 0 < (η : ℝ) := hη
  obtain ⟨φ,hvφ,hφ⟩ := norming_projection hη' hv
  let g := fun z => z - A ((M.T i).inverse z)
  have hg : LipschitzOnWith 1 (φ ∘ g) (M.T i).cell := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    rw [NNReal.coe_one,one_mul]
    exact le_of_mul_le_mul_left
      ((hφ (g u) (g v)).trans (hA.dist_le_mul u hu v hv)) hη'
  obtain ⟨f,hf',he⟩ := hg.extend_real
  have hid := scalar_identity M hf hc i A φ f he
  have heval : dist (r x) (r y) = (η : ℝ) * dist (φ (r x)) (φ (r y)) := by
    rw [dist_eq_norm,Real.dist_eq,← map_sub,← abs_of_nonneg hη'.le,← abs_mul,
      hvφ,abs_of_nonneg (norm_nonneg _)]
  calc
    dist (r x) (r y) = (η : ℝ) * dist (piece M f i x - f x) (piece M f i y - f y) := by
      rw [heval]
      unfold r
      rw [hid x hx,hid y hy]
    _ ≤ (η : ℝ) * (dist (piece M f i x) (piece M f i y) + dist (f x) (f y)) :=
      mul_le_mul_of_nonneg_left (dist_sub_sub_le _ _ _ _) hη'.le
    _ ≤ (η : ℝ) * ((K : ℝ) * dist x y + ((1 : ℝ≥0) : ℝ) * dist x y) :=
      mul_le_mul_of_nonneg_left
        (add_le_add ((hK f hf').dist_le_mul x hx y hy) (hf'.dist_le_mul x y)) hη'.le
    _ = (↑(η * (K + 1)) : ℝ) * dist x y := by
      rw [NNReal.coe_mul,NNReal.coe_add,← add_mul,mul_assoc]

end RitzPk.Completion.Geometry.PrismProxy
