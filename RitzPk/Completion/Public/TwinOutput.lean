import RitzPk.Completion.Public.TwinInsertion

/-! Actual output of one jump. The old active simplex is the entire
region in which the birth record can be reset. The new active simplex
stays disjoint from the closed seed, even if it abuts the host. -/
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

variable {m a b : ℕ} {lo up κ : ℝ} {X : Active I m}
namespace Jump
variable (J : Jump X a b lo up κ)
variable (D : Bank I K) (j : ℕ)

def filled : RawSubdivision J.grid.realization :=
  replacementRawSubdivision J.grid.realization J.host (J.filling D j) (J.outer D j)

def nextIndex : Fin (J.output D j).n :=
  FixedHost.exteriorIndex J.grid.realization J.host (J.filling D j) J.kept J.different

def parent (t : Fin (J.output D j).n) : Fin X.subdivision.mesh.n :=
  J.grid.parent ((J.filled D j).parent t)

theorem next_cell :
    ((J.output D j).T (J.nextIndex D j)) = J.grid.mesh.T J.kept :=
  FixedHost.exterior_cell _ _ _ _ _

theorem kept_in : (J.grid.mesh.T J.kept).cell ⊆ (X.subdivision.mesh.T X.active).cell :=
  J.sub J.kept_parent

def result : Active I (m+a) where
  subdivision := X.subdivision.trans (J.grid.trans (J.filled D j))
  order := wholeBoundaryOrder J.grid.realization J.order J.host (J.filling D j)
  active := J.nextIndex D j
  parent_eq := by
    change X.subdivision.parent (J.grid.parent
      (FixedHost.parent J.grid.realization J.host (J.filling D j)
        (FixedHost.exteriorIndex J.grid.realization J.host (J.filling D j) J.kept J.different))) = _
    rw [FixedHost.parent_exterior,J.kept_parent,X.parent_eq]
  offset := J.offset
  aligned := J.kept_aligned
  basis_eq i := by
    change orderedReferenceBasis (FixedHost.mesh J.grid.realization J.host (J.filling D j))
      (wholeBoundaryOrder J.grid.realization J.order J.host (J.filling D j))
      (FixedHost.exteriorIndex J.grid.realization J.host (J.filling D j) J.kept J.different) i = _
    rw [wholeBoundaryOrder_orderedBasis_exterior]
    exact J.basis_eq i
  inside := by
    change ((J.output D j).T (J.nextIndex D j)).cell ⊆ _
    rw [J.next_cell]
    exact J.kept_in.trans X.inside

def step : Between k X.subdivision.mesh (J.output D j) :=
  (J.grid.trans (J.filled D j)).fixedRefinement.subdivision k

theorem subset (t : Fin (J.output D j).n) :
    ((J.output D j).T t).cell ⊆ (X.subdivision.mesh.T (J.parent D j t)).cell :=
  (J.step D j).subset t

theorem packet_disjoint {t : Fin (J.output D j).n} (ht : t ∈ range (J.embedded D j)) :
    Disjoint ((J.output D j).T t).cell ((J.output D j).T (J.nextIndex D j)).cell := by
  rw [J.next_cell]
  exact (SuppliedNormalized.original_exterior_disjoint_interior J.grid.realization
    J.host J.kept J.different).symm.mono (J.embedded_inside D j ht) Subset.rfl

theorem born_parent {t : Fin (J.output D j).n} (ht : t ∈ J.born D j) :
    J.parent D j t = X.active := by
  obtain ⟨s,rfl⟩ := ht
  change J.grid.parent (FixedHost.parent J.grid.realization J.host (J.filling D j)
    (FixedHost.insertedIndex _ _ _ s)) = _
  rw [FixedHost.parent_inserted, J.host_parent]

/-- Ordinary children retain the exact ordered grid affine basis,
including after host replacement. -/
theorem inherited {t : Fin (J.output D j).n} (ht : J.parent D j t ≠ X.active) :
    ∃ (v : Fin (n+1) → Fin (2^b)) (σ : Equiv.Perm (Fin (n+1))),
      orderedReferenceBasis (J.output D j) (J.result D j).order t =
        RitzMain.Geometry.OrderedRefinement.macroGridCellBasis
          (orderedReferenceBasis X.subdivision.mesh X.order (J.parent D j t))
          (2^b) (pow_pos (by norm_num) b) v σ := by
  rcases FixedHost.index_cases J.grid.realization J.host (J.filling D j) t with
    ⟨u,hu,rfl⟩ | ⟨s,rfl⟩
  · have hp : J.parent D j (FixedHost.exteriorIndex J.grid.realization J.host (J.filling D j) u hu) = J.grid.parent u :=
      congrArg J.grid.parent (FixedHost.parent_exterior J.grid.realization J.host (J.filling D j) u hu)
    rw [hp] at ht ⊢
    obtain ⟨v,σ,h⟩ := J.exterior u ht
    exact ⟨v,σ,(wholeBoundaryOrder_orderedBasis_exterior J.grid.realization J.order
      J.host (J.filling D j) u hu).trans h⟩
  · exact (ht (J.born_parent D j ⟨s,rfl⟩)).elim

/-- The fine interface is never smaller than the exterior clock unit. -/
theorem transition_cell {t : Fin (J.output D j).n} (ht : J.parent D j t = X.active)
    (hn : t ∉ J.born D j) :
    lo * (dyadic m * dyadic b) ≤ diam ((J.output D j).T t).refCell ∧
    diam ((J.output D j).T t).refCell ≤ up * dyadic (m+a) ∧
    0 < physicalInradius ((J.output D j).T t).refCell ∧
    diam ((J.output D j).T t).refCell / physicalInradius ((J.output D j).T t).refCell ≤ κ := by
  rcases FixedHost.index_cases J.grid.realization J.host (J.filling D j) t with
    ⟨u,hu,rfl⟩ | ⟨s,rfl⟩
  · have hp : J.parent D j (FixedHost.exteriorIndex J.grid.realization J.host (J.filling D j) u hu) = J.grid.parent u :=
      congrArg J.grid.parent (FixedHost.parent_exterior J.grid.realization J.host (J.filling D j) u hu)
    rw [hp] at ht
    erw [FixedHost.exterior_cell]
    exact J.local_bounds u ht
  · exact (hn ⟨s,rfl⟩).elim

theorem fresh_bounds {t : Fin (J.output D j).n} (ht : J.parent D j t = X.active) :
    diam ((J.output D j).T t).refCell ≤ up * dyadic (m+a) ∧
    0 < physicalInradius ((J.output D j).T t).refCell ∧
    diam ((J.output D j).T t).refCell / physicalInradius ((J.output D j).T t).refCell ≤
      max κ (D.chart.C^2 * D.κ) := by
  by_cases hn : t ∈ J.born D j
  · obtain ⟨s,rfl⟩ := hn
    erw [FixedHost.inserted_cell]
    have hs := J.filling_shape D j s
    have hu := diam_mono (FixedHost.referenceCarrier_subset J.grid.realization J.host
      (J.filling D j) s) (Host.chart_ref_compact (J.grid.mesh.T J.host)).isBounded
    exact ⟨hu.trans (J.local_bounds J.host J.host_parent).2.1,hs.1,
      hs.2.trans (le_max_right _ _)⟩
  · obtain ⟨_,h,hp,hκ⟩ := J.transition_cell D j ht hn
    exact ⟨h,hp,hκ.trans (le_max_left _ _)⟩

end Jump

end RitzPk.Completion.Public.PolynomialHistory.Twin
