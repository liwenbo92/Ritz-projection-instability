import RitzPk.Completion.Geometry.PersistentReferenceLineageBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference
open RitzMain.Geometry.Collar (simplexBoundaryComplex)
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.AffineInterpolation
open RitzMain.Analysis.ScaleSelection Set Metric
open scoped Classical BigOperators

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

structure BirthInvariant {level : ℕ} {current : AffineBasis (Fin (d+1)) ℝ (E d)}
    (L : CellLineage level current) (J : ℕ) (a b rho κ : ℝ) : Prop where
  stage : L.birthStage ≤ J
  inradius : 0 < physicalInradius (affineBasisHull L.birth)
  shape : diam (affineBasisHull L.birth) / physicalInradius (affineBasisHull L.birth) ≤ κ
  minimum : a*dyadic L.birthLevel*rho^L.birthStage ≤ diam (affineBasisHull L.birth)
  maximum : diam (affineBasisHull L.birth) ≤ b*dyadic L.birthLevel

namespace BirthInvariant
variable {level J : ℕ} {current : AffineBasis (Fin (d+1)) ℝ (E d)}
  {L : CellLineage level current} {a b rho κ : ℝ}

theorem monoStage (h : BirthInvariant L J a b rho κ) {J' : ℕ} (hJ : J ≤ J') :
    BirthInvariant L J' a b rho κ :=
  ⟨h.stage.trans hJ, h.inradius, h.shape, h.minimum, h.maximum⟩

theorem weaken (h : BirthInvariant L J a b rho κ) {a' b' κ' : ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') (hκ : κ ≤ κ') (hrho : 0 ≤ rho) :
    BirthInvariant L J a' b' rho κ' := by
  refine ⟨h.stage, h.inradius, h.shape.trans hκ, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (dyadic_pos _).le) (pow_nonneg hrho _)).trans h.minimum
  · exact h.maximum.trans (mul_le_mul_of_nonneg_right hb (dyadic_pos _).le)

theorem rebase (h : BirthInvariant L J a b rho κ)
    {other : AffineBasis (Fin (d+1)) ℝ (E d)} (he : current = other) :
    BirthInvariant (L.rebase he) J a b rho κ :=
  ⟨h.stage, h.inradius, h.shape, h.minimum, h.maximum⟩

theorem refine (h : BirthInvariant L J a b rho κ) (q : ℕ)
    (v : Fin d → Fin (2^q)) (σ : Equiv.Perm (Fin d)) :
    BirthInvariant (L.refine q v σ) J a b rho κ :=
  ⟨h.stage, h.inradius, h.shape, h.minimum, h.maximum⟩

theorem root (stage level : ℕ) (B : AffineBasis (Fin (d+1)) ℝ (E d))
    {a b rho κ : ℝ}
    (hin : 0 < physicalInradius (affineBasisHull B))
    (hshape : diam (affineBasisHull B) / physicalInradius (affineBasisHull B) ≤ κ)
    (hmin : a*dyadic level*rho^stage ≤ diam (affineBasisHull B))
    (hmax : diam (affineBasisHull B) ≤ b*dyadic level) :
    BirthInvariant (CellLineage.root stage level B) stage a b rho κ :=
  ⟨le_rfl, hin, hshape, hmin, hmax⟩

end BirthInvariant

abbrev MeshBirthInvariant {R : FixedRealization D} {O : Order R.mesh} {level : ℕ}
    (L : MeshLineage R O level) (J : ℕ) (a b rho κ : ℝ) :=
  ∀ i, BirthInvariant (L i) J a b rho κ

namespace MeshBirthInvariant
variable {R : FixedRealization D} {O : Order R.mesh} {level J : ℕ}
  {L : MeshLineage R O level} {a b rho κ : ℝ}

theorem monoStage (h : MeshBirthInvariant L J a b rho κ) {J' : ℕ} (hJ : J ≤ J') :
    MeshBirthInvariant L J' a b rho κ := fun i => (h i).monoStage hJ

theorem weaken (h : MeshBirthInvariant L J a b rho κ) {a' b' κ' : ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') (hκ : κ ≤ κ') (hrho : 0 ≤ rho) :
    MeshBirthInvariant L J a' b' rho κ' := fun i => (h i).weaken ha hb hκ hrho

/-- Exact preservation: neither birth constants nor birth stages change
under an inherited dyadic grid operation. -/
theorem grid (h : MeshBirthInvariant L J a b rho κ) (q : ℕ) :
    MeshBirthInvariant (Grid.lineageRefine R O L q) J a b rho κ := by
  intro i
  dsimp only [Grid.lineageRefine]
  apply BirthInvariant.rebase
  exact (h _).refine q _ _

theorem data (h : MeshBirthInvariant L J a b rho κ) (i : Fin R.mesh.n) :
    0 < physicalInradius (affineBasisHull (L i).birth) ∧
    diam (affineBasisHull (L i).birth) / physicalInradius (affineBasisHull (L i).birth) ≤ κ ∧
    a*dyadic (L i).birthLevel*rho^(L i).birthStage ≤ diam (affineBasisHull (L i).birth) ∧
    diam (affineBasisHull (L i).birth) ≤ b*dyadic (L i).birthLevel ∧
    (L i).birthStage ≤ J :=
  ⟨(h i).inradius, (h i).shape, (h i).minimum, (h i).maximum, (h i).stage⟩

end MeshBirthInvariant

/-- Every original finite reference simplex has positive inradius.
Finite sums of actual diameters, reciprocals and shape ratios select
constants without presuming an attained inradius. -/
theorem exists_initial_reference_bounds (hd : 0 < d) (R : FixedRealization D) :
    ∃ a b κ : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧ ∀ i : Fin R.mesh.n,
      a ≤ diam (R.mesh.T i).refCell ∧ diam (R.mesh.T i).refCell ≤ b ∧
      0 < physicalInradius (R.mesh.T i).refCell ∧
      diam (R.mesh.T i).refCell / physicalInradius (R.mesh.T i).refCell ≤ κ := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  have hr (i : Fin R.mesh.n) : 0 < physicalInradius (R.mesh.T i).refCell := by
    rw [← FixedChart.referenceBasis_hull R.mesh i]
    obtain ⟨r, hr, hball⟩ := exists_centroid_inscribed_closedBall (FixedChart.referenceBasis R.mesh i)
    exact physicalInradius_pos_of_closedBall
      (affineBasisHull_isCompact (FixedChart.referenceBasis R.mesh i)).isBounded hr hball
  have hdiam (i : Fin R.mesh.n) : 0 < diam (R.mesh.T i).refCell := by
    have hne : ((R.mesh.T i).refCell).Nonempty := by
      rw [← FixedChart.referenceBasis_hull R.mesh i]
      exact (affineBasisHull_interior_nonempty (FixedChart.referenceBasis R.mesh i)).mono interior_subset
    have hh := physicalInradius_le_half_diam hne (Host.chart_ref_compact (R.mesh.T i)).isBounded
    linarith [hr i]
  let A := 1 + ∑ i : Fin R.mesh.n, (diam (R.mesh.T i).refCell)⁻¹
  let B := 1 + ∑ i : Fin R.mesh.n, diam (R.mesh.T i).refCell
  let K := 1 + ∑ i : Fin R.mesh.n,
    diam (R.mesh.T i).refCell / physicalInradius (R.mesh.T i).refCell
  have hA : 0 < A := by
    have hs := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (inv_pos.mpr (hdiam i)).le)
    dsimp only [A]
    linarith
  have hB : 0 < B := by
    have hs := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => (hdiam i).le)
    dsimp only [B]
    linarith
  have hK : 0 < K := by
    have hs := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
      div_nonneg (hdiam i).le (hr i).le)
    dsimp only [K]
    linarith
  refine ⟨A⁻¹, B, K, inv_pos.mpr hA, hB, hK, ?_⟩
  intro i
  have hiA : (diam (R.mesh.T i).refCell)⁻¹ ≤ A := by
    have h := Finset.single_le_sum
      (fun j (_ : j ∈ Finset.univ) => (inv_pos.mpr (hdiam j)).le) (Finset.mem_univ i)
    dsimp only [A]
    linarith
  have hprod : 1 ≤ A*diam (R.mesh.T i).refCell := by
    calc
      1 = (diam (R.mesh.T i).refCell)⁻¹ * diam (R.mesh.T i).refCell :=
        (inv_mul_cancel₀ (hdiam i).ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hiA (hdiam i).le
  have hlo : A⁻¹ ≤ diam (R.mesh.T i).refCell := by
    calc
      A⁻¹ = A⁻¹*1 := (mul_one _).symm
      _ ≤ A⁻¹*(A*diam (R.mesh.T i).refCell) :=
        mul_le_mul_of_nonneg_left hprod (inv_pos.mpr hA).le
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]
  have hup : diam (R.mesh.T i).refCell ≤ B := by
    have h := Finset.single_le_sum
      (fun j (_ : j ∈ Finset.univ) => (hdiam j).le) (Finset.mem_univ i)
    dsimp only [B]
    linarith
  have hshape : diam (R.mesh.T i).refCell / physicalInradius (R.mesh.T i).refCell ≤ K := by
    have h := Finset.single_le_sum
      (fun j (_ : j ∈ Finset.univ) => div_nonneg (hdiam j).le (hr j).le) (Finset.mem_univ i)
    dsimp only [K]
    linarith
  exact ⟨hlo, hup, hr i, hshape⟩

theorem exists_initial_birth_invariant (hd : 0 < d) (R : FixedRealization D)
    (O : Order R.mesh) :
    ∃ a b κ : ℝ, 0 < a ∧ 0 < b ∧ 0 < κ ∧
      ∀ rho : ℝ, MeshBirthInvariant (initialLineage R O) 0 a b rho κ := by
  obtain ⟨a, b, κ, ha, hb, hκ, hbounds⟩ := exists_initial_reference_bounds hd R
  refine ⟨a, b, κ, ha, hb, hκ, ?_⟩
  intro rho i
  apply BirthInvariant.root
  · simpa only [orderedReferenceBasis_hull] using (hbounds i).2.2.1
  · simpa only [orderedReferenceBasis_hull] using (hbounds i).2.2.2
  · simpa only [dyadic, pow_zero, mul_one, orderedReferenceBasis_hull] using (hbounds i).1
  · simpa only [dyadic, pow_zero, mul_one, orderedReferenceBasis_hull] using (hbounds i).2.1

section Replacement
variable (R : FixedRealization D) (O : Order R.mesh) {level : ℕ}
  (L : MeshLineage R O level) (stage : ℕ) (host : Fin R.mesh.n)
  (N : BoundaryFittedMesh (FixedHost.referenceOpen R.mesh host))
  (hboundary : simplexBoundaryComplex (FixedChart.referenceBasis R.mesh host) ≤ N.complex)

theorem inserted_orderedBasis_hull (s : simplicialTopCells N.complex) :
    affineBasisHull (orderedReferenceBasis (FixedHost.mesh R host N)
      (wholeBoundaryOrder R O host N) (FixedHost.insertedIndex R host N s)) =
      simplicialTopCellHull N.complex s := by
  rw [orderedReferenceBasis_hull, FixedHost.inserted_cell]
  rfl

/-- Only the returned filling's genuine minimum/shape and the actual
host reference diameter are used for new births. Old global minimums
are not repeatedly multiplied by the insertion penalty. -/
theorem replacement_birthInvariant {a b rho κ : ℝ}
    (hold : MeshBirthInvariant L stage a b rho κ)
    (hminimum : a*dyadic level*rho^stage ≤ N.minDiameter)
    (hmaximum : diam (R.mesh.T host).refCell ≤ b*dyadic level)
    (hshape : N.ShapeBound κ) :
    MeshBirthInvariant (replacementLineage R O L stage host N hboundary)
      stage a b rho κ := by
  intro j
  rcases FixedHost.index_cases R host N j with ⟨i, hi, rfl⟩ | ⟨s, rfl⟩
  · dsimp only [replacementLineage]
    apply BirthInvariant.rebase
    change BirthInvariant (replacementLineageAt R O L stage host N
      ((FixedHost.enumeration R host N).symm (FixedHost.enumeration R host N
        (.inl ⟨i,hi⟩)))) stage a b rho κ
    rw [Equiv.symm_apply_apply]
    unfold replacementLineageAt
    exact (hold i).rebase _
  · have hmin : a*dyadic level*rho^stage ≤ diam (simplicialTopCellHull N.complex s) :=
      hminimum.trans ((N.minDiameter_isLeast (FixedHost.referenceOpen_nonempty R.mesh host)).2 ⟨s, rfl⟩)
    have hmax : diam (simplicialTopCellHull N.complex s) ≤ b*dyadic level :=
      (Metric.diam_mono (FixedHost.referenceCarrier_subset R host N s)
        (Host.chart_ref_compact (R.mesh.T host)).isBounded).trans hmaximum
    let B := orderedReferenceBasis (FixedHost.mesh R host N) (wholeBoundaryOrder R O host N)
      (FixedHost.insertedIndex R host N s)
    have hnew : BirthInvariant (CellLineage.root stage level B) stage a b rho κ := by
      apply BirthInvariant.root
      · simpa only [B, inserted_orderedBasis_hull] using (hshape s).1
      · simpa only [B, inserted_orderedBasis_hull] using (hshape s).2
      · simpa only [B, inserted_orderedBasis_hull] using hmin
      · simpa only [B, inserted_orderedBasis_hull] using hmax
    dsimp only [replacementLineage]
    apply BirthInvariant.rebase
    change BirthInvariant (replacementLineageAt R O L stage host N
      ((FixedHost.enumeration R host N).symm (FixedHost.enumeration R host N
        (.inr s)))) stage a b rho κ
    rw [Equiv.symm_apply_apply]
    exact hnew

end Replacement
end RitzPk.Completion.Geometry.PersistentReference
