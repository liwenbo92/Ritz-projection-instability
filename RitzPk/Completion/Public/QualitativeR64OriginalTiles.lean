import RitzPk.Completion.Public.StaircaseFitting
import RitzPk.Completion.Public.FlowHeightC2
import RitzPk.Completion.Geometry.HostChartTransport

/-!
# Exact rough-height tiles before subdivision

The true scalar height is used pointwise, with only its fixed
Lipschitz bound. The interior argument uses the finite closed partition,
null transport through the actual inverse and density in the closure.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow.OriginalTiles
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.Prism FixedFlowHeight
open scoped NNReal Classical Topology

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

abbrev Controlled (X : Tile d) : Prop := ∃ C : ℝ, ClosedCellBiLipschitz X.T C

theorem controlled (X : Tile d) {K : ℝ≥0}
    (hk : LipschitzOnWith K X.T.inverse X.T.cell) : Controlled X := by
  obtain ⟨A,ha⟩ := X.lip
  let C := (A:ℝ) + (K:ℝ) + 1
  have hC : 0 < C := by unfold C; positivity
  have hA : (A:ℝ) ≤ C := by unfold C; linarith [K.coe_nonneg]
  have hK : (K:ℝ) ≤ C := by unfold C; linarith [A.coe_nonneg]
  refine ⟨C,hC,?_⟩
  intro x hx y hy
  constructor
  · have h := hk.dist_le_mul _ (X.T.mapsForward hx) _ (X.T.mapsForward hy)
    rw [X.T.leftInverse hx,X.T.leftInverse hy] at h
    rw [div_le_iff₀ hC,mul_comm _ C]
    exact h.trans (mul_le_mul_of_nonneg_right hK dist_nonneg)
  · exact (ha.dist_le_mul _ hx _ hy).trans (mul_le_mul_of_nonneg_right hA dist_nonneg)

/-- An arbitrary fixed refinement is allowed on the old side. The inverse
of its affine reference change has a finite constant on this cell. -/
theorem old_control (Q : SurfaceP1Hierarchy P.proxy) (m : ℕ) (i : Fin (Q.mesh m).n) :
    Controlled (Tile.old Q m i) := by
  let S := Q.unchanged m
  let T := (Q.mesh m).T i
  let R := Q.initial.toFixedRealization
  let T₀ := R.mesh.T (S.parent i)
  have hi : (interior T.refCell).Nonempty := by
    change (interior ((Q.mesh m).T i).refCell).Nonempty
    rw [← FixedChart.referenceBasis_hull]
    exact affineBasisHull_interior_nonempty _
  have hinj : InjOn (S.reference i) T.refCell := by
    intro x hx y hy hxy
    apply FixedChart.forward_injOn (Q.mesh m) i hx hy
    rw [S.forwardIdentity i hx,S.forwardIdentity i hy,Function.comp_apply,
      Function.comp_apply,hxy]
  have hbij : BijOn (S.reference i) T.refCell (S.reference i '' T.refCell) :=
    ⟨fun _ hx => mem_image_of_mem _ hx,hinj,fun _ hx => hx⟩
  obtain ⟨e,he,_⟩ := Host.affineEquivalence_of_reference_bijOn _ _ hi _ hbij
  have hc (x) (hx : x ∈ T.cell) : T.inverse x = e.symm (T₀.inverse x) := by
    have h : T₀.inverse x = e (T.inverse x) := by
      change _ = e.toAffineMap (T.inverse x)
      rw [he]
      exact (S.subdivision 1).coordinate i x hx
    rw [h,e.symm_apply_apply]
  obtain ⟨J,hJ⟩ := e.symm.toAffineMap.lipschitzWith_of_finiteDimensional
  let L : ℝ≥0 := ⟨R.chartBound (S.parent i),(R.chartBiLipschitz _).1.le⟩
  have hL : LipschitzOnWith L T₀.inverse T₀.cell :=
    Host.closedCell_inverse_lipschitz T₀ (R.chartBiLipschitz _)
  have hsub : T.cell ⊆ T₀.cell := (S.subdivision 1).subset i
  apply controlled (Tile.old Q m i) (K := J*L)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change dist (T.inverse x) (T.inverse y) ≤ _
  rw [hc x hx,hc y hy,NNReal.coe_mul,mul_assoc]
  exact (hJ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
    (hL.dist_le_mul _ (hsub hx) _ (hsub hy)) J.coe_nonneg)

theorem true_lip (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (F.chart P.height j ∘ F.param p b) (affineBasisHull b) := by
  obtain ⟨A,hA⟩ := (F.param p b).lipschitzWith_of_finiteDimensional
  obtain ⟨B,hB⟩ := SurfaceParent.forward_lipschitz (Q.unchanged m) F.i
  let D := max (B:ℝ) (heightScale m)
  have hD : 0 ≤ D := B.coe_nonneg.trans (le_max_left _ _)
  have hN := P.normalizedConstant_pos P.heightLip
  refine ⟨⟨P.normalizedConstant P.heightLip * (D*(A:ℝ)),by positivity⟩,
    LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  let X := F.param p b x
  let Y := F.param p b y
  have hX : X ∈ F.product := F.param_mem p b hx
  have hY : Y ∈ F.product := F.param_mem p b hy
  have hl : dist (F.place j X) (F.place j Y) ≤ D * dist X Y := by
    rw [Prod.dist_eq]
    apply max_le
    · exact (hB.dist_le_mul _ (FixedChart.referenceFace_subset _ _ _ hX.1)
        _ (FixedChart.referenceFace_subset _ _ _ hY.1)).trans
        (mul_le_mul (le_max_left _ _) (by rw [Prod.dist_eq]; exact le_max_left _ _)
          dist_nonneg hD)
    · change dist (dyadicTime m j.val + X.2*heightScale m)
        (dyadicTime m j.val + Y.2*heightScale m) ≤ _
      rw [dist_add_left,Real.dist_eq,← sub_mul,abs_mul,abs_of_pos (heightScale_pos m),
        ← Real.dist_eq,mul_comm]
      exact mul_le_mul (le_max_right _ _) (by rw [Prod.dist_eq]; exact le_max_right _ _)
        dist_nonneg hD
  have hpair := (P.actual_short.normalized_metric _
    (P.normalized_layer_subset m j (F.layer j hX)) _
    (P.normalized_layer_subset m j (F.layer j hY))).2
  change _ ≤ P.normalizedConstant P.heightLip * (D*(A:ℝ)) * dist x y
  rw [mul_assoc,mul_assoc]
  exact hpair.trans (mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_left (hA.dist_le_mul x y) hD)) hN.le)

theorem true_tile (hd : 0 < d) (F : SurfaceFacet (P := P) Q m)
    (j : Fin (2^m)) (p : F.Idx) (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ X : Tile d, F.Models P.height j p b X ∧ Controlled X := by
  obtain ⟨K,hK⟩ := true_lip F j p b
  obtain ⟨k,hk,hl⟩ := SurfaceFacet.uniform_lower (P := P) Q hd P.heightLip b
  let f := F.chart P.height j ∘ F.param p b
  have hk' := mul_pos hk (heightScale_pos m)
  have hc := hl P.actual_short F j p
  let X := Tile.parametric b f hK hk' hc
  exact ⟨X,⟨rfl,fun _ _ => rfl⟩,controlled X (Tile.parametric_inverse_lipschitz b f hK hk' hc)⟩

/-- Nonemptiness of the physical interior follows before MappedMesh
assembly. Other closed tiles cannot exhaust this tile since the inverse
would send a null carrier onto the full reference simplex. -/
theorem interior_of_partition {ι : Type} [Finite ι] (X : ι → Tile d)
    (cover : closure (Ω : Set (E d)) = ⋃ i, (X i).T.cell)
    (disj : ∀ i j, i ≠ j → AEDisjoint volume (X i).T.cell (X j).T.cell)
    (i : ι) (hi : Controlled (X i)) : (interior (X i).T.cell).Nonempty := by
  let J := {j : ι // i ≠ j}
  let K := ⋃ j : J, (X j.val).T.cell
  have hK : IsClosed K := isClosed_iUnion_of_finite (fun j : J => (X j.val).T.compactCell.isClosed)
  have hn : volume ((X i).T.cell ∩ K) = 0 := by
    unfold K
    rw [inter_iUnion]
    apply measure_iUnion_null
    intro j
    exact disj i j.val j.property
  have hex : ∃ x ∈ (X i).T.cell, x ∉ K := by
    by_contra! h
    obtain ⟨C,hC⟩ := hi
    have hsubK : (X i).T.cell ⊆ (X i).T.cell ∩ K := fun x hx => ⟨hx,h x hx⟩
    have hz : volume (X i).T.cell = 0 := measure_mono_null hsubK hn
    have hsub : affineBasisHull (X i).basis ⊆ (X i).T.inverse '' (X i).T.cell := by
      change convexHull ℝ (range (X i).basis) ⊆ _
      rw [(X i).hull]
      exact fun x hx => ⟨_,(X i).T.mapsForward hx,(X i).T.leftInverse hx⟩
    exact (affineBasisHull_volume_pos _).ne' (measure_mono_null hsub
      (Host.closedCell_inverse_image_null _ hC Subset.rfl hz))
  obtain ⟨x,hx,hxK⟩ := hex
  have hcl : x ∈ closure (Ω : Set (E d)) := by rw [cover]; exact mem_iUnion.mpr ⟨i,hx⟩
  obtain ⟨z,hz,hz'⟩ := _root_.mem_closure_iff.mp hcl _ hK.isOpen_compl hxK
  have hs : (Ω : Set (E d)) ∩ Kᶜ ⊆ (X i).T.cell := by
    intro w hw
    have hc := subset_closure hw.1
    rw [cover] at hc
    obtain ⟨j,hj⟩ := mem_iUnion.mp hc
    by_cases h : i = j
    · exact h.symm ▸ hj
    · exact (hw.2 (mem_iUnion.mpr ⟨⟨j,h⟩,hj⟩)).elim
  exact ⟨z,interior_maximal hs (Ω.isOpen.inter hK.isOpen_compl) ⟨hz',hz⟩⟩

end RitzPk.Completion.Public.QualitativeFlow.OriginalTiles
