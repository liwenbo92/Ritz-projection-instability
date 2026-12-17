import RitzPk.Completion.Public.RegularPhysicalTransport
import RitzPk.Completion.Public.PolynomialSingleConstruction

/-! The reconstructed mesh has the old vertex set, with changed interior
charts. Compare the actual extrema and transfer the *whole* amplifier.
The constants here also apply to the initial stage. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry PersistentFixed FixedChart CompatibleNodal
open NodalImage (RefShape)
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} {U : FixedRealization Ω}
  {κ L : ℝ}

namespace RegularImage
variable (X : RegularImage q U)

theorem diam_bounds (i : Fin U.mesh.n) :
    diam (U.mesh.T i).cell ≤ 2 * diam (X.raw.T i).cell ∧
    diam (X.raw.T i).cell ≤ 2 * diam (U.mesh.T i).cell := by
  constructor
  · apply diam_le_of_forall_dist_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) diam_nonneg)
    intro x hx y hy
    exact (X.lower x y).trans (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem
      (X.raw.T i).compactCell.isBounded ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩) (by norm_num))
  · apply diam_le_of_forall_dist_le (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) diam_nonneg)
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (X.upper x y).trans (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem
      (U.mesh.T i).compactCell.isBounded hx hy) (by norm_num))

theorem boundary_iff (i : Fin U.mesh.n) :
    ((X.raw.T i).cell ∩ frontier (Ω : Set (E d))).Nonempty ↔
    ((U.mesh.T i).cell ∩ frontier (Ω : Set (E d))).Nonempty := by
  conv_lhs => rw [← X.frontier_eq]
  change (X.home '' (U.mesh.T i).cell ∩ X.home '' frontier (Ω : Set (E d))).Nonempty ↔ _
  rw [← Set.image_inter X.home.injective, Set.image_nonempty]

theorem shape (hd : 0 < d) (hk : 0 < κ) (hs : RefShape U.mesh κ)
    (hL : 0 < L) (h : ∀ i, U.chartBound i ≤ L) :
    X.raw.ShapeBound (2*(2*L)^2*κ) := by
  intro i
  let V := X.rawRealization
  obtain ⟨x,hx⟩ := V.mesh.interiorsNonempty i
  have hn : (V.mesh.T i).refCell.Nonempty :=
    ⟨_, (V.mesh.T i).mapsInverse (interior_subset hx)⟩
  have ht := image_shape_bound hd V i (Set.Subset.refl _) (Host.chart_ref_compact _) hn
    (hs i).1 (hs i).2
  rw [Host.chart_forward_image] at ht
  refine ⟨ht.1,ht.2.trans ?_⟩
  have hi : 0 < U.chartBound i := (U.chartBiLipschitz i).1
  change 2*(2*U.chartBound i)^2*κ ≤ _
  gcongr
  exact h i

theorem maximum :
    U.mesh.maxDiameter ≤ 2 * X.raw.maxDiameter ∧
    X.raw.maxDiameter ≤ 2 * U.mesh.maxDiameter := by
  constructor
  · apply csSup_le U.mesh.diameterValues_nonempty
    rintro _ ⟨i,rfl⟩
    exact (X.diam_bounds i).1.trans (mul_le_mul_of_nonneg_left
      (CompatibleNodal.cell_diameter_le_maximum X.raw i) (by norm_num))
  · apply csSup_le X.raw.diameterValues_nonempty
    rintro _ ⟨i,rfl⟩
    exact (X.diam_bounds i).2.trans (mul_le_mul_of_nonneg_left
      (CompatibleNodal.cell_diameter_le_maximum U.mesh i) (by norm_num))

end RegularImage

namespace ClosedFaces.ProjectionAt
variable {P : ClosedFaces Ω q} {S : RawSubdivision P.realization}
  (X : ProjectionAt P S L) (hd : 2 ≤ d)

theorem unchanged_cell (i : Fin S.mesh.n) (hi : S.mesh.WholeMapAffine i) :
    (((X.image hd).raw.T i).cell = (S.mesh.T i).cell) ∧
      (X.image hd).raw.WholeMapAffine i := by
  refine ⟨(Set.image_congr (X.retained hd i hi)).trans (Set.image_id _),?_⟩
  obtain ⟨A,hA⟩ := hi
  refine ⟨A,?_⟩
  intro x hx
  change X.g i x = A x
  rw [X.chart i x hx,X.unchanged i ⟨A,hA⟩ _ ((S.mesh.T i).mapsForward hx),add_zero]
  exact hA hx

theorem fixed_core (K : AffineRealizationReservoir P.realization)
    {x : E d} (hx : x ∈ K.reservoir) : X.motion.displacement x = 0 := by
  have hu := subset_closure (K.inside hx)
  rw [S.mesh.cover] at hu
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  have he : S.parent i = K.host := by
    by_contra hn
    exact Set.disjoint_left.mp (SuppliedNormalized.original_exterior_disjoint_interior
      P.realization K.host (S.parent i) hn) (S.physical_subset i hi) (K.hostInside hx)
  obtain ⟨A,hA⟩ := K.affine
  apply X.unchanged i _ x hi
  refine ⟨A,?_⟩
  rw [S.forward_eq,he]
  exact hA.mono (by simpa only [he] using S.referenceInto i)

def multiplier (P : ClosedFaces Ω q) (κ : ℝ) : ℝ :=
  2*(P.cost κ + commonChartBound P.realization)

theorem multiplier_pos (P : ClosedFaces Ω q) (hk : 0 < κ) : 0 < multiplier P κ :=
  mul_pos (by norm_num) (add_pos (P.cost_pos hk) (commonChartBound_pos _))

/-- Measure the residual at the returned maximum and in the original
volume modulus. The same factor works in its argument and outside it. -/
theorem compare_rate (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (hk : 0 < κ) (Z : ProjectionAt P S (P.rate κ S.mesh.maxDiameter)) (hd : 2 ≤ d) :
    let H := (Z.image hd).raw.maxDiameter
    let a := multiplier P κ
    (∀ x, ‖Z.motion.displacement x‖ ≤ a*H*oldDerivativeModulus P.realization (a*H)) ∧
    ∀ x y, dist (Z.motion.displacement x) (Z.motion.displacement y) ≤
      a*oldDerivativeModulus P.realization (a*H)*dist x y := by
  let H := (Z.image hd).raw.maxDiameter
  let h := S.mesh.maxDiameter
  let D := commonChartBound P.realization
  let C := P.cost κ
  let a := multiplier P κ
  have hC : 0 < C := P.cost_pos hk
  have hD : 0 < D := commonChartBound_pos _
  have hh : 0 < h := (diameters_pos (by omega : 0 < d) S.mesh).2
  have hH : 0 < H := (diameters_pos (by omega : 0 < d) (Z.image hd).raw).2
  have hle : h ≤ 2*H := (Z.image hd).maximum.1
  have ha : a = 2*(C+D) := rfl
  have harg : D*h ≤ a*H := by
    rw [ha]
    nlinarith only [mul_le_mul_of_nonneg_left hle hD.le,mul_pos hC hH]
  have hfac : C*h ≤ a*H := by
    rw [ha]
    nlinarith only [mul_le_mul_of_nonneg_left hle hC.le,mul_pos hD hH]
  have hω := volumeVariation_monotone P.realization le_rfl reg
    (show D*h ∈ Ici 0 from (mul_pos hD hh).le)
    (show a*H ∈ Ici 0 from (mul_pos (multiplier_pos P hk) hH).le) harg
  constructor
  · intro x
    refine (Z.value hh.le le_rfl x).trans ?_
    change C*oldDerivativeModulus P.realization (D*h)*h ≤ a*H*oldDerivativeModulus P.realization (a*H)
    rw [mul_right_comm]
    exact mul_le_mul hfac hω (volumeVariation_nonnegative _ _) (mul_pos (multiplier_pos P hk) hH).le
  · intro x y
    refine (Z.lip x y).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact mul_le_mul (show C ≤ a by linarith only [ha,hC,hD]) hω
      (volumeVariation_nonnegative _ _) (multiplier_pos P hk).le

end ClosedFaces.ProjectionAt
end RitzPk.Completion.Public.PolynomialHistory
