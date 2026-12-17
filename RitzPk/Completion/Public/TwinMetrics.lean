import RitzPk.Completion.Public.TwinRun
import RitzPk.Completion.Public.ReturnHull
import RitzPk.Completion.Public.PolynomialLowerTransfer

/-! Uniform control of the very same meshes. No comparison of the two
clocks from above is required. The lower bound for the maximum comes
from the surviving active cell at level m. The exterior bounds come
from the original stamp at boundary level r. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Twin
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory SeedGrid
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open GridLedger
variable {D : Bank I K} {G : LocalGrids I} {j m r : ℕ}

theorem Active.diameter (X : Active I m) :
    diam (X.subdivision.mesh.T X.active).refCell = dyadic m * diam (affineBasisHull I.basis) := by
  rw [← orderedReferenceBasis_hull X.subdivision.mesh X.order X.active,
    translated_hull _ I.basis X.offset m X.basis_eq]
  exact diam_similarity _ _ _ (dyadic_pos _)

namespace Prices
variable (U : Prices D G)

theorem uniform_shapes :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {j m r : ℕ} (Y : Cursor U j m r), NodalImage.RefShape Y.site.subdivision.mesh κ := by
  obtain ⟨_,_,κ,_,_,hκ,hshape⟩ := exists_birth_descendant_bounds (by omega : 0 < n+1) U.κ U.κ_pos
  refine ⟨κ,hκ,?_⟩
  intro j m r Y t
  let L := Y.lineage t
  have h := (hshape L.birth (Y.invariant t).inradius (Y.invariant t).shape L.descendant).2.2
  rw [L.basis_eq,orderedReferenceBasis_hull] at h
  exact h

def upper : ℝ := U.c * U.u / U.rates.descendant

theorem upper_pos : 0 < U.upper := div_pos (mul_pos U.c_pos U.u_pos) U.rates.descendant_pos

end Prices

namespace Cursor
variable {U : Prices D G} (Y : Cursor U j m r)

theorem max_lower :
    U.rates.creation * dyadic m ≤ Y.site.subdivision.mesh.maxDiameter := by
  apply le_trans _ (CompatibleNodal.cell_diameter_le_maximum Y.site.subdivision.mesh Y.site.active)
  apply U.floor_of_reference Y.site.subdivision Y.site.active m
  rw [Y.site.diameter,mul_comm U.l,Grid.InitialReservoir.basis,orderedReferenceBasis_hull]
  exact mul_le_mul_of_nonneg_left (U.initial I.cell).1 (dyadic_pos _).le

theorem max_upper : Y.site.subdivision.mesh.maxDiameter ≤ U.upper * dyadic m := by
  apply csSup_le Y.site.subdivision.mesh.diameterValues_nonempty
  rintro _ ⟨t,rfl⟩
  have hb : (stamp (Y.lineage t)).2 ≤ cap U.u m r :=
    (div_le_iff₀ (dyadic_pos _)).mpr (Y.invariant t).maximum
  apply le_of_mul_le_mul_left _ U.rates.descendant_pos
  calc
    _ ≤ dyadic r * (U.c * (stamp (Y.lineage t)).2) := (Y.compare t).1
    _ ≤ dyadic r * (U.c * cap U.u m r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb U.c_pos.le) (dyadic_pos _).le
    _ = _ := by
      unfold Prices.upper cap
      field_simp [U.rates.descendant_pos.ne',(dyadic_pos r).ne'] <;> ring

theorem exterior_upper (t : Fin Y.site.subdivision.mesh.n) (hb : (stamp (Y.lineage t)).2 ≤ U.u) :
    diam (Y.site.subdivision.mesh.T t).cell ≤ U.upper * dyadic r := by
  apply le_of_mul_le_mul_left _ U.rates.descendant_pos
  calc
    _ ≤ dyadic r * (U.c * (stamp (Y.lineage t)).2) := (Y.compare t).1
    _ ≤ dyadic r * (U.c * U.u) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb U.c_pos.le) (dyadic_pos _).le
    _ = _ := by
      unfold Prices.upper
      field_simp [U.rates.descendant_pos.ne'] <;> ring

theorem boundary (t : Fin Y.site.subdivision.mesh.n)
    (ht : ((Y.site.subdivision.mesh.T t).cell ∩ frontier (Ω : Set (E (n+1)))).Nonempty) :
    U.rates.creation * dyadic r ≤ diam (Y.site.subdivision.mesh.T t).cell ∧
      diam (Y.site.subdivision.mesh.T t).cell ≤ U.upper * dyadic r := by
  rcases Y.zone t with h | ⟨hl,hu⟩
  · obtain ⟨x,hx,hx'⟩ := ht
    have hin := I.support_inside (h.1 hx)
    exact (hx'.2 (by simpa only [Ω.isOpen.interior_eq] using hin)).elim
  · exact ⟨Y.base_floor t hl,Y.exterior_upper t hu⟩

theorem fine : NodalImage.FineCurved Y.site.subdivision.mesh
    (FixedChart.commonChartBound R * U.upper) (dyadic r) := by
  intro t
  rcases Y.zone t with h | ⟨_,hu⟩
  · refine Or.inl ⟨D.chart.f.toAffineMap,?_⟩
    intro x hx
    rw [Y.site.subdivision.forward_eq,h.2]
    apply D.chart.parent
    simpa only [h.2] using Y.site.subdivision.referenceInto t hx
  · right
    have h := (div_le_iff₀ (FixedChart.commonChartBound_pos R)).mp
      (image_lower Y.site.subdivision t)
    exact h.trans ((mul_le_mul_of_nonneg_right (Y.exterior_upper t hu)
      (FixedChart.commonChartBound_pos R).le).trans_eq (by ring))

end Cursor

end RitzPk.Completion.Public.PolynomialHistory.Twin
