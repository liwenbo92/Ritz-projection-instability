import RitzPk.Completion.Geometry.ClearanceSubmesh
import RitzPk.Geometry.LinearClocks

/-!
# The accepted enclosing dyadic grid, restricted by actual clearance

All cells are existing physical simplices in one fixed enclosing simplex.
Restriction changes which full cells are present, never their shape. The
boundary estimate below uses actual corkscrew balls only. It is independent
of degree, seed, source height, Ritz operators, and later grading choices.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzMain.Geometry.OrderedRefinement
open RitzMain.Geometry.AffineInterpolation Set Metric Filter
open scoped Classical Topology

variable {d : ℕ}

local instance clearanceGridLabels_fintype (m : ℕ) :
    Fintype (OrderedGridCellLabel d (dyadicResolution m) (dyadicResolution_pos m)) := by
  unfold OrderedGridCellLabel
  exact Fintype.ofFinite _

def dyadicClearanceBases (B : AffineBasis (Fin (d+1)) ℝ (E d)) (m : ℕ) :=
  macroGridBases B (dyadicResolution m) (dyadicResolution_pos m)

def dyadicClearanceDomain (B : AffineBasis (Fin (d+1)) ℝ (E d))
    (Ω : TopologicalSpace.Opens (E d)) (m : ℕ) : TopologicalSpace.Opens (E d) :=
  clearanceDomain (dyadicClearanceBases B m) Ω (dyadic m)

def dyadicClearanceMesh (B : AffineBasis (Fin (d+1)) ℝ (E d))
    (Ω : TopologicalSpace.Opens (E d)) (m : ℕ) :
    BoundaryFittedMesh (dyadicClearanceDomain B Ω m) :=
  clearanceMesh (dyadicClearanceBases B m) Ω (dyadic m)
    (macroGridBases_inter B (dyadicResolution m) (dyadicResolution_pos m))

theorem dyadicClearanceBases_union (B : AffineBasis (Fin (d+1)) ℝ (E d)) (m : ℕ) :
    basisUnion (dyadicClearanceBases B m) = affineBasisHull B := by
  calc
    _ = (enclosingDyadicGrid B m).space :=
      (simplicialComplexFromBases_space (dyadicClearanceBases B m)
        (macroGridBases_inter B (dyadicResolution m) (dyadicResolution_pos m))).symm
    _ = _ := enclosingDyadicGrid_space B m

theorem dyadicClearanceBases_bounds
    (B : AffineBasis (Fin (d+1)) ℝ (E d)) (m : ℕ) {a b κ : ℝ}
    (hb : fullFacePhysicalDiamBounds (enclosingDyadicGrid B m)
      (a*dyadic m) (b*dyadic m))
    (hs : fullFacePhysicalShapeBound d (enclosingDyadicGrid B m) κ)
    (i : OrderedGridCellLabel d (dyadicResolution m) (dyadicResolution_pos m)) :
    a*dyadic m ≤ diam (basisHull (dyadicClearanceBases B m) i) ∧
      diam (basisHull (dyadicClearanceBases B m) i) ≤ b*dyadic m ∧
      0 < physicalInradius (basisHull (dyadicClearanceBases B m) i) ∧
      diam (basisHull (dyadicClearanceBases B m) i) /
        physicalInradius (basisHull (dyadicClearanceBases B m) i) ≤ κ := by
  let s := basisCellVertices (dyadicClearanceBases B m i)
  have hface : s ∈ (enclosingDyadicGrid B m).faces :=
    macroGridCellBasis_cell_mem_faces B (dyadicResolution m) (dyadicResolution_pos m)
      i.val.1 i.val.2 i.property
  have hcard : s.card=d+1 := physicalBasisCellVertices_card _
  have hdiam := hb s hface hcard
  have hshape := hs s hface hcard
  simpa only [s, coe_basisCellVertices] using!
    And.intro hdiam.1 (And.intro hdiam.2 hshape)

theorem dyadicClearanceDomain_compact
    (B : AffineBasis (Fin (d+1)) ℝ (E d)) (Ω : TopologicalSpace.Opens (E d)) (m : ℕ) :
    IsCompact (closure (dyadicClearanceDomain B Ω m : Set (E d))) :=
  clearanceDomain_compact (dyadicClearanceBases B m) Ω (dyadic m)

theorem dyadicClearanceDomain_inside
    (B : AffineBasis (Fin (d+1)) ℝ (E d)) (Ω : TopologicalSpace.Opens (E d)) (m : ℕ) :
    closure (dyadicClearanceDomain B Ω m : Set (E d)) ⊆ (Ω : Set (E d)) :=
  clearanceDomain_inside (dyadicClearanceBases B m) Ω (dyadic m)

theorem dyadicClearanceMesh_bounds
    (B : AffineBasis (Fin (d+1)) ℝ (E d)) (Ω : TopologicalSpace.Opens (E d))
    (m : ℕ) {a b κ : ℝ}
    (hb : fullFacePhysicalDiamBounds (enclosingDyadicGrid B m)
      (a*dyadic m) (b*dyadic m))
    (hs : fullFacePhysicalShapeBound d (enclosingDyadicGrid B m) κ) :
    (∀ s : simplicialTopCells (dyadicClearanceMesh B Ω m).complex,
      a*dyadic m ≤ diam (simplicialTopCellHull _ s) ∧
        diam (simplicialTopCellHull _ s) ≤ b*dyadic m) ∧
      (dyadicClearanceMesh B Ω m).ShapeBound κ := by
  refine ⟨?_, ?_⟩
  · exact clearanceMesh_diameter_bounds _ _ _ _
      (fun i => ⟨(dyadicClearanceBases_bounds B m hb hs i).1,
        (dyadicClearanceBases_bounds B m hb hs i).2.1⟩)
  · exact clearanceMesh_shape_bound _ _ _ _
      (fun i => (dyadicClearanceBases_bounds B m hb hs i).2.2)

/-- Quantitative single-level geometry. The factor two puts the selected
corkscrew center in the STRICT deep core. The radius `2*(b+1)*h/c` is
chosen explicitly, before any later sampling of grid levels. -/
theorem dyadicClearanceDomain_corkscrew_bound
    (B : AffineBasis (Fin (d+1)) ℝ (E d)) (Ω : TopologicalSpace.Opens (E d))
    (hcover : (Ω : Set (E d)) ⊆ affineBasisHull B)
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    {c r₀ b : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) (hb : 0 < b)
    (hballs : ∀ y ∈ frontier (Ω : Set (E d)), ∀ r : ℝ,
      0 < r → r < r₀ → ∃ z : E d, ball z (c*r) ⊆ (Ω : Set (E d)) ∩ ball y r)
    (m : ℕ)
    (hdiam : ∀ i, diam (basisHull (dyadicClearanceBases B m) i) ≤ b*dyadic m)
    (hsmall : (2*(b+1)/c)*dyadic m < r₀) :
    (dyadicClearanceDomain B Ω m : Set (E d)).Nonempty ∧
      hausdorffDist (frontier (dyadicClearanceDomain B Ω m : Set (E d)))
        (frontier (Ω : Set (E d))) ≤ max (b+1) (2*(b+1)/c)*dyadic m := by
  let U := dyadicClearanceDomain B Ω m
  let T : ℝ := (b+1)*dyadic m
  let R : ℝ := (2*(b+1)/c)*dyadic m
  have hT : 0 < T := mul_pos (by linarith) (dyadic_pos m)
  have hR : 0 < R := mul_pos (div_pos (by linarith) hc) (dyadic_pos m)
  have hcover' : (Ω : Set (E d)) ⊆ basisUnion (dyadicClearanceBases B m) := by
    rw [dyadicClearanceBases_union]
    exact hcover
  have hdeep : deepInterior (Ω : Set (E d)) T ⊆ (U : Set (E d)) := by
    simpa only [T, add_mul, one_mul] using!
      deepInterior_subset_clearanceDomain (dyadicClearanceBases B m) Ω (dyadic m)
        hfront hcover' hdiam (dyadic_pos m).le
  have hnear (y : E d) (hy : y ∈ frontier (Ω : Set (E d))) :
      ∃ z ∈ (U : Set (E d)), dist y z < R := by
    obtain ⟨z, hz⟩ := hballs y hy R hR hsmall
    have hcz : c*R=2*T := by dsimp [R, T]; field_simp [hc.ne'] <;> ring
    have hzinside := hz (mem_ball_self (mul_pos hc hR))
    have hclear : 2*T ≤ infDist z (frontier (Ω : Set (E d))) := by
      rw [← hcz]
      exact radius_le_clearance_of_ball_subset hfront (fun x hx => (hz hx).1)
    exact ⟨z, hdeep ⟨hzinside.1, (by linarith : T < 2*T).trans_le hclear⟩,
      by simpa only [mem_ball, dist_comm] using hzinside.2⟩
  have hne : (U : Set (E d)).Nonempty := by
    obtain ⟨y, hy⟩ := hfront
    obtain ⟨z, hz, _⟩ := hnear y hy
    exact ⟨z, hz⟩
  refine ⟨hne, hausdorffDist_le_of_infDist ?_ ?_ ?_⟩
  · exact mul_nonneg (le_trans (by linarith : 0 ≤ b+1) (le_max_left _ _)) (dyadic_pos m).le
  · intro x hx
    have h := clearanceDomain_frontier_upper (dyadicClearanceBases B m) Ω (dyadic m)
      hfront hcover' hdiam (dyadic_pos m).le hx
    have h' : infDist x (frontier (Ω : Set (E d))) ≤ T := by
      simpa only [T, add_mul, one_mul] using h
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (dyadic_pos m).le)
  · intro y hy
    obtain ⟨z, hz, hdist⟩ := hnear y hy
    have hyout : y ∉ (U : Set (E d)) := by
      intro hyU
      have hyΩ := dyadicClearanceDomain_inside B Ω m (subset_closure hyU)
      exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr Ω.isOpen)) hy hyΩ
    exact (frontier_distance_le_inner_distance U hyout hz).trans
      (hdist.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (dyadic_pos m).le))

/-- A fixed skip makes any actual maxima inside two positive dyadic
envelopes antitone, with a finite successor ratio. No selected maximum
is identified with either envelope. -/
theorem dyadic_envelope_clock {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ L : ℕ, 1 ≤ L ∧ b*dyadic L ≤ a ∧
      ∀ (m₀ : ℕ) (H : ℕ → ℝ),
      (∀ m, a*dyadic (linearLevel m₀ L m) ≤ H m ∧
        H m ≤ b*dyadic (linearLevel m₀ L m)) →
      Antitone H ∧ Tendsto H atTop (𝓝 0) ∧
        ∀ m, H m ≤ max 1 (b/(a*dyadic L))*H (m+1) := by
  have ht : Tendsto (fun n => b*dyadic n) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul b
  obtain ⟨L, hL, hLa⟩ := ((eventually_ge_atTop 1).and (ht.eventually (Iio_mem_nhds ha))).exists
  refine ⟨L, hL, hLa.le, ?_⟩
  intro m₀ H hbounds
  have hstep (m : ℕ) :
      dyadic (linearLevel m₀ L (m+1)) = dyadic (linearLevel m₀ L m)*dyadic L := by
    simp only [linearLevel, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, dyadic, pow_add]
  have hanti : Antitone H := by
    apply antitone_nat_of_succ_le
    intro m
    calc
      H (m+1) ≤ b*dyadic (linearLevel m₀ L (m+1)) := (hbounds (m+1)).2
      _ = (b*dyadic L)*dyadic (linearLevel m₀ L m) := by rw [hstep]; ring
      _ ≤ a*dyadic (linearLevel m₀ L m) :=
        mul_le_mul_of_nonneg_right hLa.le (dyadic_pos _).le
      _ ≤ H m := (hbounds m).1
  have hlim : Tendsto H atTop (𝓝 0) := by
    have hup : Tendsto (fun m => b*dyadic (linearLevel m₀ L m)) atTop (𝓝 0) := by
      simpa only [mul_zero] using!
        (dyadic_tendsto_zero.comp (linearLevel_tendsto m₀ L hL)).const_mul b
    exact squeeze_zero (fun m => (mul_pos ha (dyadic_pos _)).le.trans (hbounds m).1)
      (fun m => (hbounds m).2) hup
  refine ⟨hanti, hlim, ?_⟩
  intro m
  have hR : 0 ≤ b/(a*dyadic L) := div_nonneg hb.le (mul_pos ha (dyadic_pos L)).le
  have hlo := mul_le_mul_of_nonneg_left (hbounds (m+1)).1 hR
  have heq : (b/(a*dyadic L))*(a*dyadic (linearLevel m₀ L (m+1))) =
      b*dyadic (linearLevel m₀ L m) := by
    rw [hstep]
    field_simp [ha.ne', (dyadic_pos L).ne'] <;> ring
  rw [heq] at hlo
  exact ((hbounds m).2.trans hlo).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      ((mul_pos ha (dyadic_pos _)).le.trans (hbounds (m+1)).1))

end RitzPk.Completion.Geometry
