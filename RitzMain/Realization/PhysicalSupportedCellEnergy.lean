import RitzMain.Realization.PhysicalNodalGluing
import RitzMain.Analysis.AffineCellEnergy
import RitzMain.Analysis.H01Energy
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! An exact sum of cell energies for support in a finite physical cell union. -/

noncomputable section
set_option autoImplicit false

namespace RitzMain.Analysis.Sobolev
open Set MeasureTheory
open scoped BigOperators

variable {d : ℕ}

theorem physicalTopCellInteriors_pairwise_disjoint
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) :
    Pairwise (fun s t : simplicialTopCells R =>
      Disjoint (interior (simplicialTopCellHull R s)) (interior (simplicialTopCellHull R t))) := by
  classical
  intro s t hst
  have hnot : ¬ s.val ⊆ t.val := by
    intro h
    exact hst (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [s.property.2, t.property.2])))
  obtain ⟨z, hz, hzt⟩ := Finset.not_subset.mp hnot
  let B := physicalTopCellBasis R s
  have hzr : z ∈ range B := by
    rw [range_physicalTopCellBasis]; exact hz
  obtain ⟨i, hi⟩ := hzr
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have hp : 0 < B.coord i x := by
    change x ∈ interior (convexHull ℝ (s.val : Set (E d))) at hx
    rw [← range_physicalTopCellBasis R s, AffineBasis.interior_convexHull] at hx
    exact hx i
  have hint : x ∈ convexHull ℝ ((s.val : Set (E d)) ∩ (t.val : Set (E d))) :=
    R.inter_subset_convexHull s.property.1 t.property.1 ⟨interior_subset hx, interior_subset hx'⟩
  have hz0 : EqOn (B.coord i) (AffineMap.const ℝ (E d) (0 : ℝ))
      (convexHull ℝ ((s.val : Set (E d)) ∩ (t.val : Set (E d)))) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro y ⟨hys, hyt⟩
    have hyr : y ∈ range B := by
      rw [range_physicalTopCellBasis]; exact hys
    obtain ⟨k, rfl⟩ := hyr
    have hne : i ≠ k := by
      rintro rfl
      exact hzt (hi ▸ hyt)
    exact B.coord_apply_ne hne
  exact (ne_of_gt hp) (hz0 hint)

theorem integral_physicalTopCellUnion {J : Type*} [Fintype J]
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (p : J → simplicialTopCells R)
    (hp : Function.Injective p) {f : E d → ℝ} (hf : Integrable f volume) :
    (∫ x in ⋃ j, simplicialTopCellHull R (p j), f x) =
      ∑ j, ∫ x in simplicialTopCellHull R (p j), f x := by
  let S := fun j => simplicialTopCellHull R (p j)
  have hAE (j : J) : interior (S j) =ᵐ[volume] S j :=
    interior_ae_eq_of_null_frontier ((convex_convexHull ℝ _).addHaar_frontier volume)
  have hAEU : (⋃ j, interior (S j)) =ᵐ[volume] ⋃ j, S j :=
    Filter.EventuallyEq.iUnion hAE
  calc
    _ = ∫ x in ⋃ j, interior (S j), f x := by rw [Measure.restrict_congr_set hAEU]
    _ = ∑ j, ∫ x in interior (S j), f x := by
      apply integral_iUnion_fintype (fun _ => isOpen_interior.measurableSet) _ (fun _ => hf.integrableOn)
      intro i j hij
      exact physicalTopCellInteriors_pairwise_disjoint R (fun h => hij (hp h))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Measure.restrict_congr_set (hAE j)]

theorem H01_dirichlet_eq_sum_on_supported_topCells {J : Type*} [Fintype J]
    (Ω : TopologicalSpace.Opens (E d)) (R : _root_.Geometry.SimplicialComplex ℝ (E d))
    (p : J → simplicialTopCells R) (hp : Function.Injective p) (u v : H01 Ω)
    (hu : (H01_value Ω u : E d → ℝ) =ᵐ[
      volume.restrict (⋃ j, simplicialTopCellHull R (p j))ᶜ] 0) :
    H01_dirichlet Ω u v = ∑ j, ∫ x in simplicialTopCellHull R (p j),
      inner ℝ (H01_gradient Ω u x) (H01_gradient Ω v x) := by
  let K := ⋃ j, simplicialTopCellHull R (p j)
  have hK : IsCompact K := isCompact_iUnion (fun j => simplicialTopCellHull_isCompact R (p j))
  have hzero : (H01_gradient Ω u : E d → E d) =ᵐ[volume.restrict Kᶜ] (fun _ => 0) := by
    have h := H01_gradient_eq_affineRieszGradient_ae_on Ω u
      hK.isClosed.isOpen_compl (AffineMap.const ℝ (E d) (0 : ℝ)) hu
    simpa [affineRieszGradient] using h
  rw [H01_dirichlet_eq_integral, ← integral_physicalTopCellUnion R p hp
    (H01_dirichlet_integrable Ω u v)]
  symm
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [(ae_restrict_iff' hK.isClosed.measurableSet.compl).mp hzero] with x hx hxK
  rw [hx hxK, inner_zero_left]

end RitzMain.Analysis.Sobolev
