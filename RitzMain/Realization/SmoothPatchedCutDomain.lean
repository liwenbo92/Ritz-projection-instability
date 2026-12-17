import RitzMain.Realization.SmoothMixedCellHeightBounds

/-! The global patched affine cut has exactly the inward-image domain and boundary. -/

set_option autoImplicit false
noncomputable section

namespace RitzMain.Geometry.C2LevelRayData
open Set Metric RitzMain.Analysis.Sobolev

variable {d : ℕ} {Ω : Set (E d)} {hC2 : HasOneSidedC2Boundary Ω}

set_option maxHeartbeats 1300000 in
theorem patchedNodal_exact_cut_domain
    (D : C2LevelRayData Ω hC2) (hΩ : IsOpen Ω) (hΓ : (frontier Ω).Nonempty)
    (Q : _root_.Geometry.SimplicialComplex ℝ (E d)) (hQ : Q.faces.Finite)
    {P : Set (E d)} (hP : Convex ℝ P) (hInt : (interior P).Nonempty)
    (hQP : Q.space = P) (hΩP : Ω ⊆ P)
    (A H : ℝ)
    (hSides : ∀ y : E d, D.innerRadius / 4 ≤ infDist y (frontier Ω) →
      (D.patchedVertexHeight A H y < 0 ↔ y ∈ Ω) ∧
        (0 < D.patchedVertexHeight A H y ↔ y ∉ closure Ω))
    (hDiameter : ∀ s : simplicialTopCells Q, diam (simplicialTopCellHull Q s) ≤ D.innerRadius / 4)
    (U : Set (E d)) (hU : IsOpen U) (hcl : closure U ⊆ Ω)
    (hAway : ∀ x, x ∉ thickening (D.innerRadius / 2) (frontier Ω) → (x ∈ U ↔ x ∈ Ω))
    (hNear : ∀ x ∈ thickening (D.innerRadius / 2) (frontier Ω),
      (x ∈ U ↔ simplicialNodalInterpolant Q D.ρ x < -(A * H ^ 2)) ∧
      (x ∈ frontier U ↔ simplicialNodalInterpolant Q D.ρ x = -(A * H ^ 2)) ∧
      (x ∉ closure U ↔ -(A * H ^ 2) < simplicialNodalInterpolant Q D.ρ x)) :
    let g := simplicialNodalInterpolant Q (D.patchedVertexHeight A H)
    U = {x ∈ P | g x < 0} ∧ closure U = {x ∈ P | g x ≤ 0} ∧
      frontier U = {x ∈ P | g x = 0} := by
  let g := simplicialNodalInterpolant Q (D.patchedVertexHeight A H)
  have hCover := physicalCellHulls_cover_convex_carrier Q hQ hP hInt hQP
  have hAt (x : E d) (hx : x ∈ P) :
      (x ∈ U ↔ g x < 0) ∧ (x ∈ closure U ↔ g x ≤ 0) ∧ (x ∈ frontier U ↔ g x = 0) := by
    obtain ⟨s, hs⟩ := mem_iUnion.mp (hCover ▸ hx)
    by_cases hNear' : x ∈ thickening (D.innerRadius / 2) (frontier Ω)
    · have hEq : g x = simplicialNodalInterpolant Q D.ρ x + A * H ^ 2 :=
        D.patchedNodal_eq_on_near hΓ Q A H hDiameter s hs hNear'
      obtain ⟨hNeg, hZero, hPos⟩ := hNear x hNear'
      rw [hEq]
      refine ⟨hNeg.trans ⟨fun h => by linarith, fun h => by linarith⟩,
        ?_, hZero.trans ⟨fun h => by linarith, fun h => by linarith⟩⟩
      constructor
      · intro hc
        exact le_of_not_gt fun hp => hPos.mpr (by linarith) hc
      · intro hle
        by_contra hn
        have hp := hPos.mp hn
        linarith
    · obtain ⟨hNeg, _, hNz⟩ :=
        D.patchedNodal_signs_on_far hΩ hΓ Q A H hSides hDiameter s hs hNear'
      have hMem : x ∈ U ↔ g x < 0 := (hAway x hNear').trans hNeg.symm
      have hCl : x ∈ closure U ↔ x ∈ U :=
        ⟨fun h => (hAway x hNear').mpr (hcl h), fun h => subset_closure h⟩
      have hFront : x ∉ frontier U := by
        intro h
        exact h.2 (hU.interior_eq.symm ▸ hCl.mp h.1)
      exact ⟨hMem, hCl.trans (hMem.trans ⟨le_of_lt, fun h => lt_of_le_of_ne h hNz⟩),
        iff_of_false hFront hNz⟩
  have hUP : U ⊆ P := subset_closure.trans (hcl.trans hΩP)
  have hCP : closure U ⊆ P := hcl.trans hΩP
  have hFP : frontier U ⊆ P := frontier_subset_closure.trans hCP
  refine ⟨?_, ?_, ?_⟩
  · ext x
    exact ⟨fun h => ⟨hUP h, (hAt x (hUP h)).1.mp h⟩, fun h => (hAt x h.1).1.mpr h.2⟩
  · ext x
    exact ⟨fun h => ⟨hCP h, (hAt x (hCP h)).2.1.mp h⟩, fun h => (hAt x h.1).2.1.mpr h.2⟩
  · ext x
    exact ⟨fun h => ⟨hFP h, (hAt x (hFP h)).2.2.mp h⟩, fun h => (hAt x h.1).2.2.mpr h.2⟩

end RitzMain.Geometry.C2LevelRayData
