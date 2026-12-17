import RitzMain.Realization.EnclosingDyadicGrid
import RitzMain.Realization.QuantitativeGridTransport
import RitzMain.Realization.SmoothVertexSeparation
import RitzMain.Geometry.NormalizedHostCompactness

/-! An actual dyadic enclosing background with uniformly separated clipping
heights at every moved node. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace RitzMain.Geometry.C2LevelRayData
open Set Metric Filter RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open scoped Classical

/-- Fix the physical enclosing simplex and the final size and shape constants
before the threshold coefficient and the dyadic resolution are introduced. -/
theorem exists_signSeparated_dyadic_grids {d : ℕ} [NeZero d] {Ω : Set (E d)}
    {hC2 : HasOneSidedC2Boundary Ω} (D : C2LevelRayData Ω hC2)
    (hcompact : IsCompact (closure Ω)) :
    ∃ (b : AffineBasis (Fin (d + 1)) ℝ (E d)) (a b₀ κ δ : ℝ) (m₀ : ℕ),
      closure Ω ∪ thickening (D.outerRadius + 1) (frontier Ω) ⊆ interior (affineBasisHull b) ∧
      0 < a ∧ 0 < b₀ ∧ 0 < κ ∧ 0 < δ ∧
      ∀ (A : ℝ) (m : ℕ), m₀ ≤ m →
        let H := dyadic m
        b₀ * H ≤ D.innerRadius / 4 ∧
        ∃ (F : E d ≃ₜ E d) (Q : _root_.Geometry.SimplicialComplex ℝ (E d)),
          Q.space = affineBasisHull b ∧ Q.faces.Finite ∧
          (∀ s ∈ Q.faces, ∃ t ∈ (enclosingDyadicGrid b m).faces, s = t.image F) ∧
          (∀ t ∈ (enclosingDyadicGrid b m).faces, ∀ z ∈ t, F z = z + D.vertexNudge A δ H z) ∧
          fullFacePhysicalDiamBounds Q (a * H) (b₀ * H) ∧ fullFacePhysicalShapeBound d Q κ ∧
          ∀ s ∈ Q.faces, ∀ y ∈ s, δ * H ≤ |D.patchedVertexHeight A H y| := by
  letI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩⟩
  letI : Nontrivial (E d) := inferInstance
  let S := closure Ω ∪ thickening (D.outerRadius + 1) (frontier Ω)
  have hS : Bornology.IsBounded S :=
    hcompact.isBounded.union (hcompact.isBounded.subset frontier_subset_closure).thickening
  obtain ⟨b, hb⟩ := exists_simplex_enclosing_bounded S hS
  let U : TopologicalSpace.Opens (E d) := ⟨interior (affineBasisHull b), isOpen_interior⟩
  have hU : closure (U : Set (E d)) = affineBasisHull b := by
    change closure (interior (affineBasisHull b)) = affineBasisHull b
    have hconv : Convex ℝ (affineBasisHull b) := convex_convexHull ℝ _
    exact (hconv.closure_interior_eq_closure_of_nonempty_interior
      (affineBasisHull_interior_nonempty b)).trans (affineBasisHull_isCompact b).isClosed.closure_eq
  obtain ⟨a, b₀, κ, ha, hb₀, hκ, hGrid⟩ := exists_enclosingDyadicGrid_physical_bounds b
  let r₀ := (a / κ) / (2 * ((d + 1 : ℕ) : ℝ))
  have hr₀ : 0 < r₀ := by
    dsimp only [r₀]
    exact div_pos (div_pos ha hκ) (by positivity)
  let δ := r₀ / (16 * ((D.WBound : ℝ) + 1))
  have hδ : 0 < δ := div_pos hr₀ (by positivity)
  let B := (3 / 2) * b₀
  have hB : 0 < B := by dsimp only [B]; positivity
  let C := 1 + B + 4 * δ + 4 * δ * (D.WBound : ℝ) + δ
  have hC : 0 < C := by dsimp only [C]; positivity
  let η := min 1 (min D.timeRadius (D.innerRadius / 4))
  have hη : 0 < η := lt_min zero_lt_one (lt_min D.time_pos (by linarith [D.inner_pos]))
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    (dyadic_tendsto_zero.eventually (gt_mem_nhds (div_pos hη hC)))
  refine ⟨b, a / 2, B, 3 * κ, δ, m₀, hb, half_pos ha, hB, by positivity, hδ, ?_⟩
  intro A m hm
  let H := dyadic m
  have hH : 0 < H := dyadic_pos m
  have hCH : C * H < η := by
    rw [mul_comm]
    exact (lt_div_iff₀ hC).1 (hm₀ m hm)
  have hControl (c : ℝ) (hc : c ≤ C) : c * H < η :=
    (mul_le_mul_of_nonneg_right hc hH.le).trans_lt hCH
  have hηone : η ≤ 1 := min_le_left _ _
  have hηtime : η ≤ D.timeRadius := (min_le_right _ _).trans (min_le_left _ _)
  have hηinner : η ≤ D.innerRadius / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hδW : 0 ≤ 4 * δ * (D.WBound : ℝ) := by positivity
  have hBscale : B * H ≤ D.innerRadius / 4 :=
    ((hControl B (by dsimp only [C]; linarith [hδ.le, hδW])).trans_le hηinner).le
  have hOrigScale : b₀ * H ≤ 1 := by
    apply ((hControl b₀ ?_).trans_le hηone).le
    dsimp only [C, B]
    linarith [hδ.le, hb₀.le, hδW]
  have hTime : 4 * δ * H ≤ D.timeRadius :=
    ((hControl (4 * δ) (by dsimp only [C]; linarith [hδ.le, hδW, hB.le])).trans_le hηtime).le
  have hMove : (4 * δ * (D.WBound : ℝ)) * H ≤ D.innerRadius / 4 :=
    ((hControl _ (by dsimp only [C]; linarith [hδ.le, hB.le])).trans_le hηinner).le
  have hδscale : δ * H ≤ 1 :=
    ((hControl δ (by dsimp only [C]; linarith [hδ.le, hδW, hB.le])).trans_le hηone).le
  let R := enclosingDyadicGrid b m
  let v := D.vertexNudge A δ H
  let V := (4 * δ * (D.WBound : ℝ)) * H
  obtain ⟨hDiam, hShape⟩ := hGrid m
  have hBall (s : simplicialTopCells R) :
      ∃ z, closedBall z (r₀ * H) ⊆ simplicialTopCellHull R s := by
    let p : ↥s.val → E d := Subtype.val
    obtain ⟨z, hz⟩ := R.nonempty_of_mem_faces s.property.1
    letI : Nonempty (↥s.val) := ⟨⟨z, hz⟩⟩
    have hRange : range p = (s.val : Set (E d)) := by
      ext x
      simp [p]
    have hRad : (a / κ) * H ≤ physicalInradius (convexHull ℝ (range p)) := by
      rw [hRange]
      obtain ⟨hr, hratio⟩ := hShape s.val s.property.1 s.property.2
      have hlo := (hDiam s.val s.property.1 s.property.2).1
      have hhi := (div_le_iff₀ hr).1 hratio
      calc
        (a / κ) * H = (a * H) / κ := by ring
        _ ≤ _ := (div_le_iff₀ hκ).2 (by simpa only [mul_comm] using hlo.trans hhi)
    have hB := closedBall_centroid_subset_of_physicalInradius p _
      (mul_pos (div_pos ha hκ) hH) hRad
    rw [hRange, Fintype.card_coe, s.property.2] at hB
    have hRadEq : (a / κ) * H / (2 * ((d + 1 : ℕ) : ℝ)) = r₀ * H := by
      dsimp only [r₀]
      ring
    exact ⟨_, by simpa only [hRadEq, simplicialTopCellHull] using hB⟩
  have hSupport (s : simplicialTopCells R) (z : E d) (hz : z ∈ s.val) (hnz : v z ≠ 0) :
      simplicialTopCellHull R s ⊆ (U : Set (E d)) := by
    obtain ⟨w, hw, hzw⟩ := mem_thickening_iff.mp
      (D.vertexNudge_nonzero_mem_thickening A δ H hnz)
    intro y hy
    have hzT : z ∈ simplicialTopCellHull R s := subset_convexHull ℝ _ hz
    have hyz : dist y z ≤ 1 :=
      (dist_le_diam_of_mem (simplicialTopCellHull_isBounded R s) hy hzT).trans
        ((hDiam s.val s.property.1 s.property.2).2.trans hOrigScale)
    have hyw : dist y w < D.outerRadius + 1 := calc
      dist y w ≤ dist y z + dist z w := dist_triangle _ _ _
      _ < 1 + D.innerRadius := add_lt_add_of_le_of_lt hyz hzw
      _ ≤ D.outerRadius + 1 := by linarith [D.inner_le_outer_half, D.outer_pos]
    exact hb (Or.inr (mem_thickening_iff.mpr ⟨w, hw, hyw⟩))
  have hV : ∀ z, ‖v z‖ ≤ V := D.vertexNudge_norm_le A hδ.le hH.le
  have hVnonneg : 0 ≤ V := by dsimp only [V]; positivity
  have hSmall : 2 * V / (r₀ * H) ≤ 1 / 2 := by
    have he : δ * (16 * ((D.WBound : ℝ) + 1)) = r₀ := by
      dsimp only [δ]
      exact div_mul_cancel₀ _ (by positivity)
    have hW : 16 * δ * (D.WBound : ℝ) ≤ r₀ := by nlinarith [hδ.le]
    have hWH := mul_le_mul_of_nonneg_right hW hH.le
    apply (div_le_iff₀ (mul_pos hr₀ hH)).2
    dsimp only [V]
    nlinarith only [hWH]
  obtain ⟨F, Q, hQ, hQfin, hFaces, hVtx, hQdiam, hQshape⟩ :=
    exists_uniform_movedGrid b U hU R (enclosingDyadicGrid_finite b m) (enclosingDyadicGrid_space b m)
      v hVnonneg (mul_pos hr₀ hH) hV hBall hSupport hSmall hDiam hShape
  refine ⟨hBscale, F, Q, hQ, hQfin, hFaces, hVtx, ?_, hQshape, ?_⟩
  · change fullFacePhysicalDiamBounds Q ((a / 2) * H) (B * H)
    have haEq : (a / 2) * H = a * dyadic m / 2 := by dsimp only [H]; ring
    have hbEq : B * H = (3 / 2) * (b₀ * dyadic m) := by dsimp only [B, H]; ring
    rw [haEq, hbEq]
    exact hQdiam
  · intro s hs y hy
    obtain ⟨t, ht, rfl⟩ := hFaces s hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    rw [hVtx t ht z hz]
    by_cases hFront : (frontier Ω).Nonempty
    · exact D.patchedVertexHeight_nudge_separated hFront A hδ hH hTime hMove hδscale z
    · have hEmpty : frontier Ω = ∅ := not_nonempty_iff_eq_empty.mp hFront
      simp only [patchedVertexHeight, hEmpty, thickening_empty, mem_empty_iff_false, if_false]
      split_ifs <;> simpa only [abs_neg, abs_one] using hδscale

end RitzMain.Geometry.C2LevelRayData
