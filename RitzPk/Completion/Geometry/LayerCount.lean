import RitzPk.Completion.Geometry.NormalizedReferenceMeasure
import RitzMain.Suspension.SuspensionPhysicalVolumes

/-!
# Counting selected mapped cells by their physical volume

The inball and volume estimates concern the actual closed physical
cells. No differentiability or determinant bounds enter. The volume
of the union counts each selected cell once by AE disjointness.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory
open scoped BigOperators ENNReal

variable {d : ℕ}

private theorem layer_cell_volume (hd : 2 ≤ d) {a κ H : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hH : 0 < H) (T : MappedCell d)
    (hs : a * H ≤ diam T.cell) (hr : 0 < physicalInradius T.cell)
    (hshape : diam T.cell / physicalInradius T.cell ≤ κ) :
    ((a / (2*κ))^d * volume.real (closedBall (0 : E d) 1)) * H^d ≤ volume.real T.cell := by
  obtain ⟨z,hz⟩ := NormalizedReference.physical_ball_of_shape (by omega : 0 < d) T hκ
    ((mul_pos ha hH).trans_le hs) hr hshape
  have hscale : a / (2*κ) * H ≤ diam T.cell / (2*κ) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hs (by positivity)
  have hball : closedBall z (a / (2*κ) * H) ⊆ T.cell :=
    (closedBall_subset_closedBall hscale).trans hz
  calc
    _ = volume.real (closedBall z (a / (2*κ) * H)) := by
      rw [Measure.addHaar_real_closedBall' volume z (by positivity : 0 ≤ a / (2*κ) * H)]
      simp only [E,finrank_euclideanSpace_fin,mul_pow] <;> ring
    _ ≤ _ := measureReal_mono hball T.compactCell.measure_lt_top.ne

private theorem layer_sum_volume {Ω : TopologicalSpace.Opens (E d)}
    (M : MappedMesh Ω) (I : Finset (Fin M.n)) :
    (∑ i : I, volume.real (M.T i.val).cell) =
      (volume (⋃ i ∈ I, (M.T i).cell)).toReal := by
  have hu : (⋃ i ∈ I, (M.T i).cell) = ⋃ i : I, (M.T i.val).cell := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩
    · intro hx
      obtain ⟨i,h⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨i.val,i.property,h⟩
  have hp : Pairwise (fun i j : I =>
      AEDisjoint volume (M.T i.val).cell (M.T j.val).cell) := by
    intro i j hij
    exact M.aeDisjoint (fun he => hij (Subtype.ext he))
  rw [hu]
  exact (volumeReal_iUnion_of_compact_euclidean (fun i : I => (M.T i.val).cell)
    (fun i => (M.T i.val).compactCell) hp).symm

/-- A single packing constant for every mesh and every selected subset
whose cells have diameter at least a times the true maximum. -/
theorem layer_packing (hd : 2 ≤ d) {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : TopologicalSpace.Opens (E d)}
      (M : MappedMesh Ω) (I : Finset (Fin M.n)), 0 < M.maxDiameter →
      (∀ i ∈ I, a * M.maxDiameter ≤ diam (M.T i).cell) → M.ShapeBound κ →
      (I.card : ℝ) * M.maxDiameter ^ d ≤
        C * (volume (⋃ i ∈ I, (M.T i).cell)).toReal := by
  have hv : 0 < volume.real (closedBall (0 : E d) 1) := by
    have hb : 0 < volume (ball (0 : E d) 1) :=
      isOpen_ball.measure_pos volume ⟨0,mem_ball_self zero_lt_one⟩
    exact ENNReal.toReal_pos (hb.trans_le (measure_mono ball_subset_closedBall)).ne'
      (isCompact_closedBall (0 : E d) 1).measure_lt_top.ne
  let c := (a / (2*κ))^d * volume.real (closedBall (0 : E d) 1)
  have hc : 0 < c := mul_pos (pow_pos (div_pos ha (by positivity : 0 < 2*κ)) d) hv
  refine ⟨c⁻¹,inv_pos.mpr hc,?_⟩
  intro Ω M I hH hsize hs
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ hc).mpr
  calc
    _ = ∑ _i : I, c * M.maxDiameter^d := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] <;> ring
    _ ≤ ∑ i : I, volume.real (M.T i.val).cell :=
      Finset.sum_le_sum (fun i _ => layer_cell_volume hd ha hκ hH (M.T i.val)
        (hsize i.val i.property) (hs i.val).1 (hs i.val).2)
    _ = _ := layer_sum_volume M I

/-- A physical strip-volume bound of order H gives the layer-count
bound with real exponent 1-d and the same uniform packing factor. -/
theorem layer_count (hd : 2 ≤ d) {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : TopologicalSpace.Opens (E d)}
      (M : MappedMesh Ω) (I : Finset (Fin M.n)), 0 < M.maxDiameter →
      (∀ i ∈ I, a * M.maxDiameter ≤ diam (M.T i).cell) → M.ShapeBound κ →
      ∀ B : ℝ, (volume (⋃ i ∈ I, (M.T i).cell)).toReal ≤ B * M.maxDiameter →
        (I.card : ℝ) ≤ C * B * M.maxDiameter ^ ((1 : ℝ) - (d : ℝ)) := by
  obtain ⟨C,hC,hpack⟩ := layer_packing hd ha hκ
  refine ⟨C,hC,?_⟩
  intro Ω M I hH hsize hs B hvol
  rw [sub_eq_add_neg,Real.rpow_add hH,Real.rpow_one,Real.rpow_neg hH.le,
    Real.rpow_natCast,← mul_assoc,← div_eq_mul_inv]
  apply (le_div_iff₀ (pow_pos hH d)).mpr
  exact (hpack M I hH hsize hs).trans
    ((mul_le_mul_of_nonneg_left hvol hC.le).trans_eq (mul_assoc _ _ _).symm)

end RitzPk.Completion.Geometry
