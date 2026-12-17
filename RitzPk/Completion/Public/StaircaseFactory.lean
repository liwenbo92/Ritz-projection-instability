import RitzPk.Completion.Public.StaircaseCurvature
import RitzPk.Completion.Geometry.ParametricTile
import RitzPk.Completion.Geometry.TileInradius

/-!
# Construct the physical staircase tiles with one common budget

First fix the reference inball, the atlas curvature bound and the
co-Lipschitz margin. Only then select a height, facet, layer and pivot.
The parameterized tile keeps the smooth ambient chart, even though
its agreement with the physical staircase is required only on the hull.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation Set Metric
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.Prism
open scoped BigOperators NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {P : FixedFlowHeight Ω}

/-- Uniform estimates and the literal chart identity for every
staircase simplex. No separation or global tiling hypothesis enters. -/
theorem uniform_tiles (Q : SurfaceP1Hierarchy P.proxy) (hd : 0 < d) (L : ℝ≥0)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ B : SplitBounds, ∀ (m : ℕ) (shift : ℝ),
      P.ShortHeight (fun x => Q.nodal m P.height x - shift) L →
      ∀ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx),
        ∃ X : Tile d, F.Models (fun x => Q.nodal m P.height x - shift) j p b X ∧
          (0 < physicalInradius X.T.cell ∧
            diam X.T.cell / physicalInradius X.T.cell ≤ B.shape) ∧
          (B.a * heightScale m ≤ diam X.T.cell ∧ diam X.T.cell ≤ B.b * heightScale m) ∧
          CollarRegular X (prismScale m) B.curvature B.inverseCost := by
  let S := convexHull ℝ (range b)
  obtain ⟨c,hc⟩ := affineBasisHull_interior_nonempty b
  have hc' : c ∈ interior S := hc
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc')
  obtain ⟨C,hC⟩ := uniform_charts (P := P) Q L b
  obtain ⟨k,hk,hlower⟩ := uniform_lower (P := P) Q hd L b
  let G := ∑ i, ‖coordDerivative b i‖
  have hG : 0 ≤ G := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let U := P.normalizedConstant L * max Q.b 1
  have hN := P.normalizedConstant_pos L
  have hU : 0 < U := mul_pos hN (zero_lt_one.trans_le (le_max_right _ _))
  let B : SplitBounds :=
    { a := 1 / P.normalizedConstant L
      b := U
      shape := U / (k * r)
      curvature := ⟨(C : ℝ) * diam S ^ 2,mul_nonneg C.coe_nonneg (sq_nonneg _)⟩
      inverseCost := ⟨G / k,div_nonneg hG hk.le⟩
      a_pos := div_pos one_pos hN
      b_pos := hU
      shape_pos := div_pos hU (mul_pos hk hr) }
  refine ⟨B,?_⟩
  intro m shift H F j p
  obtain ⟨f,hsmooth,he,hder,K,hK⟩ := hC m shift H F j p
  have hH := heightScale_pos m
  have hkH := mul_pos hk hH
  have hl (x : E d) (hx : x ∈ S) (y : E d) (hy : y ∈ S) :
      k * heightScale m * dist x y ≤ dist (f x) (f y) := by
    rw [he hx,he hy]
    exact hlower H F j p x hx y hy
  let X := Tile.parametric b f hK hkH hl
  have hX : F.Models (fun x => Q.nodal m P.height x - shift) j p b X := ⟨rfl,he⟩
  have hsize : B.a * heightScale m ≤ diam X.T.cell ∧
      diam X.T.cell ≤ B.b * heightScale m := by
    rw [hX.cell_eq]
    exact F.sizes H j p
  have hradius : k * heightScale m * r ≤ physicalInradius X.T.cell :=
    X.inradius_lower hd hr hball hkH hl
      (fun x hx => (hsmooth x (interior_subset hx)).of_le (by norm_num))
  have hpos := (mul_pos hkH hr).trans_le hradius
  refine ⟨X,hX,⟨hpos,?_⟩,hsize,?_⟩
  · apply (div_le_iff₀ hpos).mpr
    calc
      diam X.T.cell ≤ U * heightScale m := hsize.2
      _ = B.shape * (k * heightScale m * r) := by
        change _ = U / (k*r) * (k * heightScale m * r)
        field_simp [hk.ne',hr.ne'] <;> ring
      _ ≤ B.shape * physicalInradius X.T.cell :=
        mul_le_mul_of_nonneg_left hradius B.shape_pos.le
  · constructor
    · exact fun x hx => (hsmooth x hx).differentiableAt (by norm_num)
    · refine ⟨C * prismScale m ^ 2,hder,?_⟩
      simp only [NNReal.coe_mul]
      change (C : ℝ) * (↑(prismScale m ^ 2) : ℝ) * diam S ^ 2 ≤
        ((C : ℝ) * diam S ^ 2) * (↑(prismScale m ^ 2) : ℝ)
      exact le_of_eq (by ring)
    · refine ⟨_,Tile.parametric_inverse_lipschitz b f hK hkH hl,?_⟩
      change G * (1 / (k * heightScale m)) * heightScale m ≤ G / k
      apply le_of_eq
      field_simp [hk.ne',hH.ne'] <;> ring

end RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
