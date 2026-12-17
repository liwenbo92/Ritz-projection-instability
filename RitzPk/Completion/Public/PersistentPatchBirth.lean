import RitzPk.Completion.Public.PersistentPlacedPatch

/-! A retained patch gives a birth indexed by the literal completed tree.
The lower diameter constant is charged at insertion, exactly once. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set
open scoped Classical

variable {n k j m : ℕ} {Ω B D : TopologicalSpace.Opens (E (n+1))}
  {H : PersistentHistoryConstants (n+1) k} {A : Calibration H B}
  {U : MappedMesh Ω} {M : MappedMesh D} {e : Fin U.n ≃ Fin M.n}

def birthPlacement (c : E (n+1)) {r : ℝ} (hr : 0 < r) : E (n+1) ≃ᵃ[ℝ] E (n+1) := by
  apply AffineEquiv.ofBijective (φ := physicalSectionScaleAffine c r)
  refine ⟨physicalSectionScale_injective c hr.ne', ?_⟩
  intro y
  refine ⟨r⁻¹ • (y - c), ?_⟩
  change c + r • (r⁻¹ • (y - c)) = y
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  abel

namespace RetainedPatch
variable (P : RetainedPatch A j m U M e)

/-- Every placed cell satisfies the lower bound, with no hypothesis
on the diameters of the exterior cells. -/
theorem diameter (t : simplicialTopCells (A.placed j m P.center).complex) :
    H.creationLower * (dyadic m * H.rho^(j+1)) ≤ Metric.diam (U.T (P.embed t)).cell := by
  let I := H.catalogue
  let L := (I.input (j+1)).mesh
  obtain ⟨s, rfl⟩ := (affinePlacedTopCellEquiv L P.center (A.scale_pos m)).surjective t
  rw [P.sourceCell]
  change _ ≤ Metric.diam (simplicialTopCellHull
    (affinePlacedMesh L P.center (A.scale_pos m)).complex
    (affinePlacedTopCell L P.center (A.scale_pos m) s))
  rw [affinePlacedTopCell_hull]
  have hdiam : Metric.diam (physicalSectionScale P.center (dyadic m * A.η) ''
      simplicialTopCellHull L.complex s) =
      dyadic m * A.η * Metric.diam (simplicialTopCellHull L.complex s) :=
    diam_similarity _ P.center _ (A.scale_pos m)
  rw [hdiam]
  have hs : I.minimum * I.ratio^(2*(I.intercept+I.slope*(j+1))) ≤
      Metric.diam (simplicialTopCellHull L.complex s) :=
    (I.input (j+1)).minBound.trans
      ((L.minDiameter_isLeast (catalogue_outer_nonempty H)).2 ⟨s, rfl⟩)
  refine (mul_le_mul_of_nonneg_right A.creation_le
    (mul_nonneg (dyadic_pos m).le (pow_nonneg H.rho_pos.le _))).trans ?_
  rw [← mul_assoc, H.rho_eq]
  change AffineInsertionScale.minConstant (A.η * I.minimum) I.ratio I.intercept *
    dyadic m * (AffineInsertionScale.ratio I.ratio I.slope)^(j+1) ≤ _
  rw [AffineInsertionScale.min_identity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (A.scale_pos m).le)
  exact le_of_eq (by ring)

/-- Changing from the catalogue index to the literal completed mesh is
one equality transport. The range identity preserves every birth label. -/
theorem birth :
    ∃ b : PersistentAmplifierBirth U H j, range b.cell = range P.embed ∧
      ∀ t, H.creationLower * (dyadic m * H.rho^(j+1)) ≤ Metric.diam (U.T (b.cell t)).cell := by
  let a := birthPlacement P.center (A.scale_pos m)
  have h : ∃ f : simplicialTopCells
        (H.seed.geometry.completedMesh (H.creationTreeDepth j)).complex ↪ Fin U.n,
      range f = range P.embed ∧ ∀ t, a '' simplicialTopCellHull
        (H.seed.geometry.completedMesh (H.creationTreeDepth j)).complex t = (U.T (f t)).cell := by
    rw [← H.creationMesh_eq j]
    let L := (H.catalogue.input (j+1)).mesh
    let v := affinePlacedTopCellEquiv L P.center (A.scale_pos m)
    refine ⟨v.toEmbedding.trans P.embed, ?_, ?_⟩
    · ext i
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨v s, rfl⟩
      · rintro ⟨t, rfl⟩
        obtain ⟨s, rfl⟩ := v.surjective t
        exact ⟨s, rfl⟩
    · intro s
      change _ = (U.T (P.embed (affinePlacedTopCell L P.center (A.scale_pos m) s))).cell
      rw [P.sourceCell]
      exact (affinePlacedTopCell_hull L P.center (A.scale_pos m) s).symm
  obtain ⟨f, hr, hi⟩ := h
  refine ⟨⟨a, f, hi⟩, hr, ?_⟩
  intro s
  have ht : f s ∈ range P.embed := by
    rw [← hr]
    exact ⟨s, rfl⟩
  obtain ⟨t, ht⟩ := ht
  change _ ≤ Metric.diam (U.T (f s)).cell
  rw [← ht]
  exact P.diameter t

end RetainedPatch
end RitzPk.Completion.Public.PolynomialHistory
