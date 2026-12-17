import RitzPk.Completion.Geometry.HostChartTransport
import RitzPk.Completion.Public.AvailableHostGeometry
import RitzPk.Analysis.MappedRefinement

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set
open Public.AvailableHost

variable {d : ℕ}

/-- Whole-cell affine injectivity supplies an actual ambient affine
equivalence, using equality of the two ambient finite dimensions. -/
theorem affineEquivalence_of_reference_bijOn
    (S T : Set (E d)) (hInt : (interior S).Nonempty)
    (A : E d →ᵃ[ℝ] E d) (hA : BijOn A S T) :
    ∃ e : E d ≃ᵃ[ℝ] E d, e.toAffineMap=A ∧ BijOn e S T := by
  have hai : Function.Injective A := affine_injective_of_injOn hInt hA.2.1
  have hli : Function.Injective A.linear := A.linear_injective_iff.mpr hai
  have hls : Function.Surjective A.linear :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mp hli
  have has : Function.Surjective A := by
    intro y
    obtain ⟨x,hx⟩ := hls (y-A 0)
    refine ⟨x,?_⟩
    simpa only [vadd_eq_add,add_zero,hx,sub_add_cancel] using A.map_vadd (0:E d) x
  exact ⟨AffineEquiv.ofBijective (φ:=A) ⟨hai,has⟩,rfl,hA⟩

/-- Every original subChart, including a noncanonical reference
parametrization, has the genuine whole-cell affine inverse needed to
transport all polynomial coefficients. -/
theorem unchanged_subChart_equivalence (H : NormalizedHost d)
    (S : UnchangedHostSubdivision H) (i : Fin S.mapped.n) :
    ∃ e : E d ≃ᵃ[ℝ] E d,
      BijOn e (S.mapped.T i).refCell
        (simplicialTopCellHull S.refMesh.complex (S.referenceCell i)) ∧
      EqOn (S.mapped.T i).forward (H.chart.forward ∘ e) (S.mapped.T i).refCell := by
  obtain ⟨A,hA,hmap⟩ := S.subChart i
  have hInt : (interior (S.mapped.T i).refCell).Nonempty := by
    rw [← referenceBasis_hull S.mapped i]
    exact affineBasisHull_interior_nonempty (referenceBasis S.mapped i)
  obtain ⟨e,he,hBij⟩ := affineEquivalence_of_reference_bijOn _ _ hInt A hA
  refine ⟨e,hBij,?_⟩
  change EqOn (S.mapped.T i).forward (H.chart.forward ∘ e.toAffineMap) _
  rw [he]
  exact hmap

/-- The two carriers agree because the original forward identity
covers the entire target reference simplex. -/
theorem cell_eq_of_unchanged_bijOn (coarse fine : MappedCell d)
    (A : E d →ᵃ[ℝ] E d) (hA : BijOn A fine.refCell coarse.refCell)
    (hmap : EqOn fine.forward (coarse.forward ∘ A) fine.refCell) :
    fine.cell=coarse.cell := by
  apply Set.Subset.antisymm (cell_subset_of_unchanged_map coarse fine A hA.1 hmap)
  intro x hx
  obtain ⟨y,hy,he⟩ := hA.2.2 (coarse.mapsInverse hx)
  have hfy : fine.forward y=x := by
    rw [hmap hy]
    change coarse.forward (A y)=x
    rw [he,coarse.rightInverse hx]
  exact hfy ▸ fine.mapsForward hy

/-- The inverse-coordinate formula holds pointwise on the actual
complete physical cell, not merely at its vertices or almost everywhere. -/
theorem inverse_coordinate_of_affineEquiv (coarse fine : MappedCell d)
    (A : E d ≃ᵃ[ℝ] E d) (hA : BijOn A fine.refCell coarse.refCell)
    (hmap : EqOn fine.forward (coarse.forward ∘ A) fine.refCell) :
    ∀ x ∈ fine.cell, fine.inverse x=A.symm (coarse.inverse x) := by
  intro x hx
  have he := inverse_coordinate_of_unchanged_map coarse fine A.toAffineMap hA.1 hmap x hx
  change coarse.inverse x = A (fine.inverse x) at he
  simpa only [A.symm_apply_apply] using! (congrArg A.symm he).symm

/-- All coefficients are transported through the actual affine
inverse, preserving the complete total-degree space. -/
theorem physicalPolynomial_reparametrize (coarse fine : MappedCell d)
    (A : E d ≃ᵃ[ℝ] E d) (hA : BijOn A fine.refCell coarse.refCell)
    (hmap : EqOn fine.forward (coarse.forward ∘ A) fine.refCell)
    {k : ℕ} (c : Coefficients d k) :
    ∃ b : Coefficients d k, EqOn (fine.physicalPolynomial c)
      (coarse.physicalPolynomial b) fine.cell := by
  have hp : (fun y => evalPolynomial c (A.symm y)) ∈ totalDegreeSpace d k :=
    totalDegree_comp_affine ⟨c,rfl⟩ A.symm.toAffineMap
  obtain ⟨b,hb⟩ := (mem_totalDegreeSpace_iff _).mp hp
  refine ⟨b,?_⟩
  intro x hx
  change evalPolynomial c (fine.inverse x)=evalPolynomial b (coarse.inverse x)
  rw [inverse_coordinate_of_affineEquiv coarse fine A hA hmap x hx,hb]

/-- Conversely every full target-cell polynomial pulls back through
the actual forward affine coordinate map, with no trace restriction. -/
theorem physicalPolynomial_pullback (coarse fine : MappedCell d)
    (A : E d →ᵃ[ℝ] E d) (hA : MapsTo A fine.refCell coarse.refCell)
    (hmap : EqOn fine.forward (coarse.forward ∘ A) fine.refCell)
    {k : ℕ} (c : Coefficients d k) :
    ∃ b : Coefficients d k, EqOn (coarse.physicalPolynomial c)
      (fine.physicalPolynomial b) fine.cell := by
  have hp : (fun y => evalPolynomial c (A y)) ∈ totalDegreeSpace d k :=
    totalDegree_comp_affine ⟨c,rfl⟩ A
  obtain ⟨b,hb⟩ := (mem_totalDegreeSpace_iff _).mp hp
  refine ⟨b,?_⟩
  intro x hx
  change evalPolynomial c (coarse.inverse x)=evalPolynomial b (fine.inverse x)
  rw [inverse_coordinate_of_unchanged_map coarse fine A hA hmap x hx,hb]

end RitzPk.Completion.Geometry.Host
