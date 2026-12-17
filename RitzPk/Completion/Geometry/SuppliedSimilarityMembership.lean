import RitzPk.Completion.Geometry.SuppliedSimilarityPairing

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.SuppliedSimilarity
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical ENNReal

variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

section Cells
variable (c : E d) {r : ℝ} (hr : 0<r) (T S : MappedCell d)
  (A : E d≃ᵃ[ℝ]E d) (hA : BijOn A T.refCell S.refCell)
  (hmap : ∀ ξ∈T.refCell, S.forward (A ξ)=map c r (T.forward ξ))

include hr hA hmap
theorem cell_image_eq : map c r '' T.cell=S.cell := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact cell_map_mem c hr T S A.toAffineMap hA.1 hmap hx
  · intro y hy
    obtain ⟨ξ,hξ,hAξ⟩ := hA.2.2 (S.mapsInverse hy)
    refine ⟨T.forward ξ,T.mapsForward hξ,?_⟩
    rw [← hmap ξ hξ,hAξ,S.rightInverse hy]

theorem inverse_maps_cell : MapsTo (inv c r) S.cell T.cell := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := (cell_image_eq c hr T S A hA hmap).symm ▸ hy
  rw [← hxy,inv_map c hr]
  exact hx

theorem physicalPolynomial_inv {k : ℕ} (a : Coefficients d k) :
    ∃ b : Coefficients d k, ∀ y∈S.cell,
      T.physicalPolynomial a (inv c r y)=S.physicalPolynomial b y := by
  have hp : (fun ξ => evalPolynomial a (A.symm ξ))∈totalDegreeSpace d k :=
    totalDegree_comp_affine ⟨a,rfl⟩ A.symm.toAffineMap
  obtain ⟨b,hb⟩ := (mem_totalDegreeSpace_iff _).mp hp
  refine ⟨b,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := (cell_image_eq c hr T S A hA hmap).symm ▸ hy
  rw [inv_map c hr]
  change evalPolynomial a (T.inverse x)=evalPolynomial b (S.inverse (map c r x))
  rw [cell_inverse_map c hr T S A.toAffineMap hA.1 hmap hx,hb]
  change _ = evalPolynomial a (A.symm (A (T.inverse x)))
  rw [A.symm_apply_apply]

end Cells

section Mesh
variable (c : E d) {r : ℝ} (hr : 0<r) (himage : imageOpen c hr D≤Ω)
  (M : MappedMesh D) (N : MappedMesh Ω)
  (parent : Fin M.n → Fin N.n) (A : Fin M.n → E d≃ᵃ[ℝ]E d)
  (hA : ∀ j, BijOn (A j) (M.T j).refCell (N.T (parent j)).refCell)
  (hmap : ∀ j ξ, ξ∈(M.T j).refCell →
    (N.T (parent j)).forward (A j ξ)=map c r ((M.T j).forward ξ))
  (hexterior : ∀ i, (∃ j,parent j=i) ∨
    Disjoint (N.T i).cell (imageOpen c hr D:Set (E d))) (k : ℕ)

include hA hmap hexterior
theorem transported_dual_mem (z : (M.pkStage k).V) :
    H01_inclusion himage (H01L c hr D z.val)∈(N.pkStage k).V := by
  apply (mem_fullMappedP_iff Ω (fun _=>k) N.T _).mpr
  intro i
  rcases hexterior i with ⟨j,rfl⟩ | hmiss
  · obtain ⟨a,ha⟩ := (mem_fullMappedP_iff D (fun _=>k) M.T z.val).mp z.property j
    obtain ⟨b,hb⟩ := physicalPolynomial_inv c hr (M.T j) (N.T (parent j))
      (A j) (hA j) (hmap j) a
    have hpoly := ae_inv_restrict c hr (N.T (parent j)).compactCell.measurableSet
      (M.T j).compactCell.measurableSet
      (inverse_maps_cell c hr (M.T j) (N.T (parent j)) (A j) (hA j) (hmap j)) ha
    refine ⟨b,?_⟩
    filter_upwards [ae_restrict_of_ae (H01L_value_ae c hr D z.val),hpoly,
      ae_restrict_mem (N.T (parent j)).compactCell.measurableSet] with x hx hp hxcell
    exact hx.trans (hp.trans (hb x hxcell))
  · refine ⟨0,?_⟩
    have hz := (H01_zero_outside (imageOpen c hr D) (H01L c hr D z.val).property).1
    filter_upwards [ae_restrict_of_ae hz,ae_restrict_mem (N.T i).compactCell.measurableSet]
      with x hx hxcell
    change H01_value (imageOpen c hr D) (H01L c hr D z.val) x=
      (N.T i).physicalPolynomial (0:Coefficients d k) x
    rw [show H01_value (imageOpen c hr D) (H01L c hr D z.val) x = 0 from
      hx (fun h => Set.disjoint_left.mp hmiss hxcell h)]
    simp [MappedCell.physicalPolynomial,evalPolynomial]

theorem placed_dual_mem (z : (M.pkStage k).V) :
    place c hr himage z.val∈(N.pkStage k).V := by
  have h := (N.pkStage k).V.smul_mem ((r^(d-2))⁻¹)
    (transported_dual_mem c hr himage M N parent A hA hmap hexterior k z)
  simpa only [place,compensated,map_smul] using! h

end Mesh

end RitzPk.Completion.SuppliedSimilarity
