import RitzPk.Completion.Public.TwinBudget

/-! Extend all the lineages over a jump. The records are reset exactly
inside the old active cell. The conforming exterior may change its actual
indices twice, but its stamps are unchanged. -/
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
variable {D : Bank I K} {G : LocalGrids I} {U : Prices D G}
  {i j m r a b : ℕ}

theorem image_lower (F : RawSubdivision R) (t : Fin F.mesh.n) :
    diam (F.mesh.T t).refCell / FixedChart.commonChartBound R ≤ diam (F.mesh.T t).cell := by
  have h := (FixedChart.image_diameter_bounds (R.mesh.T (F.parent t))
    (FixedChart.common_biLipschitz R (F.parent t)) (F.referenceInto t)
    (Host.chart_ref_compact (F.mesh.T t))).1
  rw [F.original_image t] at h
  exact h

theorem Prices.floor_of_reference (U : Prices D G) (F : RawSubdivision R) (t : Fin F.mesh.n)
    (q : ℕ) (h : U.l * dyadic q ≤ diam (F.mesh.T t).refCell) :
    U.rates.creation * dyadic q ≤ diam (F.mesh.T t).cell := by
  calc
    _ ≤ U.l / FixedChart.commonChartBound R * dyadic q :=
      mul_le_mul_of_nonneg_right U.interface_cost (dyadic_pos _).le
    _ = U.l * dyadic q / FixedChart.commonChartBound R := div_mul_eq_mul_div _ _ _
    _ ≤ _ := (div_le_div_of_nonneg_right h
      (FixedChart.commonChartBound_pos R).le).trans (image_lower F t)

namespace Cursor
variable (Y : Cursor U i m r) (J : Jump Y.site a b G.lo G.up G.κ)

theorem protect (j : ℕ) (t : Fin (J.output D j).n)
    (h : Protected Y.site (J.parent D j t)) : Protected (J.result D j) t :=
  ⟨(J.subset D j t).trans h.1,h.2⟩

set_option maxHeartbeats 1000000 in
theorem child (j : ℕ) (hij : i ≤ j) (hab : a ≤ b) (t : Fin (J.output D j).n) :
    ∃ L : CellLineage (r+b)
      (orderedReferenceBasis (J.output D j) (J.result D j).order t),
      BirthInvariant L j 0 (cap U.u (m+a) (r+b)) 1 U.κ ∧
      (Protected (J.result D j) t ∨ (U.l ≤ (stamp L).2 ∧ (stamp L).2 ≤ U.u)) ∧
      (J.parent D j t ≠ Y.site.active → stamp (Y.lineage (J.parent D j t)) = stamp L) := by
  by_cases ht : J.parent D j t = Y.site.active
  · have hz : Protected Y.site (J.parent D j t) := by
      rw [ht]
      exact ⟨Y.site.inside,Y.site.parent_eq⟩
    obtain ⟨hmax,hp,hκ⟩ := J.fresh_bounds D j ht
    refine ⟨CellLineage.root j (r+b) _,?_,Or.inl (Y.protect J j t hz),
      fun hn => (hn ht).elim⟩
    apply BirthInvariant.root
    · rw [orderedReferenceBasis_hull]
      exact hp
    · rw [orderedReferenceBasis_hull]
      exact hκ.trans U.shape
    · simp only [zero_mul]
      exact diam_nonneg
    · rw [orderedReferenceBasis_hull,cap,div_mul_cancel₀ _ (dyadic_pos _).ne']
      exact hmax.trans (mul_le_mul_of_nonneg_right U.high (dyadic_pos _).le)
  · obtain ⟨v,σ,h⟩ := J.inherited D j ht
    let L := ((Y.lineage (J.parent D j t)).refine b v σ).rebase h.symm
    have hL := (((Y.invariant (J.parent D j t)).refine b v σ).rebase h.symm).monoStage hij
    refine ⟨L,hL.weaken le_rfl (cap_mono U.u_pos hab m r) le_rfl zero_le_one,?_,fun _ => rfl⟩
    exact (Y.zone (J.parent D j t)).imp (Y.protect J j t) (fun he => he)

theorem allocation_lower (j : ℕ) (hab : a ≤ b) (t : Fin (J.output D j).n)
    (ht : J.parent D j t = Y.site.active) (he : t ∉ range (J.embedded D j)) :
    U.rates.creation * dyadic (r+b) ≤ diam ((J.output D j).T t).cell := by
  by_cases hn : t ∈ J.born D j
  · exact (mul_le_mul U.rates.collar (dyadic_le_of_le (Nat.add_le_add Y.before hab))
      (dyadic_pos _).le D.w_pos.le).trans (J.remaining D j hn he)
  · apply U.floor_of_reference (J.result D j).subdivision t (r+b)
    have hadd : dyadic (r+b) = dyadic r * dyadic b := by
      unfold dyadic
      rw [pow_add]
    rw [hadd]
    exact (mul_le_mul U.low
      (mul_le_mul_of_nonneg_right (dyadic_le_of_le Y.before) (dyadic_pos _).le)
      (mul_pos (dyadic_pos _) (dyadic_pos _)).le G.lo_pos.le).trans
        (J.transition_cell D j ht hn).1

end Cursor

end RitzPk.Completion.Public.PolynomialHistory.Twin
