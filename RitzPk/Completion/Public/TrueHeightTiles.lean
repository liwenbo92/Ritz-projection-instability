import RitzPk.Completion.Public.TrueHeightAtlas
import RitzPk.Completion.Public.StaircaseFactory

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy} {m : ℕ}

def trueCost (Q : SurfaceP1Hierarchy P.proxy) : ℝ≥0 :=
  ⟨max Q.macroScale 1,Q.macroScale_pos.le.trans (le_max_left _ _)⟩

private def pairTime (v : E d →ᵃ[ℝ] E d) (t : E d →ᵃ[ℝ] ℝ) :
    E d →ᵃ[ℝ] (E d × ℝ) where
  toFun x := (v x,t x)
  linear := v.linear.prod t.linear
  map_vadd' x w := Prod.ext (v.map_vadd x w) (t.map_vadd x w)

theorem true_coordinates (F : SurfaceFacet (P := P) Q m)
    (j : Fin (2^m)) (p : F.Idx) (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (g₀ : E d → ℝ) (he : EqOn g₀ P.height (frontier (P.proxy : Set (E d)))) :
    ∃ z : Q.Flag, ∃ T : E d →ᵃ[ℝ] (E d × ℝ),
      MapsTo T (convexHull ℝ (range b)) (P.actualBox Q z) ∧
      (∀ x ∈ convexHull ℝ (range b), ∀ y ∈ convexHull ℝ (range b),
        dist (T x) (T y) ≤ (trueCost Q : ℝ)*heightScale m) ∧
      EqOn (P.actualMap Q g₀ z ∘ T) (F.chart P.height j ∘ F.param p b)
        (convexHull ℝ (range b)) := by
  let D := (Q.mesh m).referenceFace F.i F.s
  let S := convexHull ℝ (range b)
  let g := ((Q.mesh m).T F.i).forward
  let v := (LinearMap.fst ℝ (E d) ℝ).toAffineMap.comp (F.param p b)
  let w := (LinearMap.snd ℝ (E d) ℝ).toAffineMap.comp (F.param p b)
  let t := AffineMap.const ℝ (E d) (dyadicTime m j.val) + (heightScale m) • w
  have hv {x : E d} (hx : x ∈ S) : v x ∈ D := (F.param_mem p b hx).1
  have hw {x : E d} (hx : x ∈ S) : w x ∈ Icc (0:ℝ) 1 := (F.param_mem p b hx).2
  have ht (x : E d) : t x = (F.place j (F.param p b x)).2 := by
    change dyadicTime m j.val + heightScale m * (F.param p b x).2 =
      dyadicTime m j.val + (F.param p b x).2 * heightScale m
    rw [mul_comm (heightScale m)]
  have hside {x : E d} (hx : x ∈ S) : g (v x) ∈ frontier (P.proxy : Set (E d)) :=
    F.side ⟨v x,hv hx,rfl⟩
  have hn : D.Nonempty :=
    ⟨v (b 0),hv (subset_convexHull ℝ _ (mem_range_self _))⟩
  obtain ⟨i,s,hside₀,A,hA,hg⟩ := Q.macro_owner m F.i F.s F.side hn
  let z : Q.Flag := ⟨(i,s),hside₀⟩
  let T := pairTime (A.comp v) t
  refine ⟨z,T,?_,?_,?_⟩
  · intro x hx
    refine ⟨hA (hv hx),?_⟩
    change t x ∈ Icc (0:ℝ) 1
    rw [ht]
    exact (P.normalized_layer_subset m j (F.layer j (F.param_mem p b hx))).2
  · intro x hx y hy
    have h₁ : dist (A (v x)) (A (v y)) ≤ Q.macroScale * heightScale m :=
      Q.patch_distance m F.i F.s z A hA hg (hv hx) (hv hy)
    have h₂ : dist (t x) (t y) ≤ 1*heightScale m := by
      change dist (dyadicTime m j.val + heightScale m * w x)
        (dyadicTime m j.val + heightScale m * w y) ≤ _
      rw [dist_add_left,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (heightScale_pos m),
        one_mul]
      have hle : |w x-w y| ≤ 1 := abs_le.mpr (by
        constructor <;> linarith [(hw hx).1,(hw hx).2,(hw hy).1,(hw hy).2])
      exact (mul_le_mul_of_nonneg_left hle (heightScale_pos m).le).trans_eq (mul_one _)
    change dist (A (v x),t x) (A (v y),t y) ≤ max Q.macroScale 1 * heightScale m
    simp only [Prod.dist_eq]
    have hp := (heightScale_pos m).le
    exact max_le (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp))
      (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp))
  · intro x hx
    change P.actualMap Q g₀ z (A (v x),t x) = P.flow (g (v x),
      (F.place j (F.param p b x)).2 * P.height (g (v x)))
    have hf : (Q.initial.mesh.T z.val.1).forward (A (v x)) = g (v x) := hg (hv hx)
    rw [P.actual_eval Q g₀ z _ (hA (hv hx)),hf,ht x,he (hside hx)]

theorem uniform_true_charts (Q : SurfaceP1Hierarchy P.proxy)
    (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 2)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ C : ℝ≥0, ∀ (m : ℕ),
      ∀ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx),
        ∃ f : E d → E d, (∀ x ∈ convexHull ℝ (range b), ContDiffAt ℝ 2 f x) ∧
          EqOn f (F.chart P.height j ∘ F.param p b)
            (convexHull ℝ (range b)) ∧
          LipschitzOnWith (C * prismScale m ^ 2) (fderiv ℝ f) (convexHull ℝ (range b)) ∧
          ∃ K : ℝ≥0, LipschitzOnWith K f (convexHull ℝ (range b)) := by
  obtain ⟨g,K,heq,hK⟩ := P.actual_uniform Q hreg
  obtain ⟨C,hC⟩ := Prism.small_affine_chart (Z := E d × ℝ) b (trueCost Q) K
  refine ⟨C,?_⟩
  intro m F j p
  obtain ⟨z,T,hT,hdiam,he⟩ := F.true_coordinates j p b g heq
  obtain ⟨hs,hl,hf⟩ := hC (prismScale m) T (P.actualMap Q g z) (P.actualBox Q z)
    hT hdiam (hK z).1 (hK z).2
  exact ⟨_,hs,he,hl,hf⟩

open RitzMain.Geometry.AffineInterpolation RitzPk.Completion.Geometry.Prism
open scoped BigOperators

theorem uniform_true_tiles (Q : SurfaceP1Hierarchy P.proxy) (hd : 0 < d)
    (hreg : HasOneSidedRegularBoundary (Ω : Set (E d)) 2)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ B : SplitBounds, ∀ (m : ℕ),
      ∀ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx),
        ∃ X : Tile d, F.Models P.height j p b X ∧
          (0 < physicalInradius X.T.cell ∧
            diam X.T.cell / physicalInradius X.T.cell ≤ B.shape) ∧
          (B.a * heightScale m ≤ diam X.T.cell ∧ diam X.T.cell ≤ B.b * heightScale m) ∧
          CollarRegular X (prismScale m) B.curvature B.inverseCost ∧ CellwiseLift.Chart2 X.T := by
  let L := P.heightLip
  have H : P.ShortHeight P.height L := P.actual_short
  let S := convexHull ℝ (range b)
  obtain ⟨c,hc⟩ := affineBasisHull_interior_nonempty b
  have hc' : c ∈ interior S := hc
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc')
  obtain ⟨C,hC⟩ := uniform_true_charts (P := P) Q hreg b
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
  intro m F j p
  obtain ⟨f,hsmooth,he,hder,K,hK⟩ := hC m F j p
  have hH := heightScale_pos m
  have hkH := mul_pos hk hH
  have hl (x : E d) (hx : x ∈ S) (y : E d) (hy : y ∈ S) :
      k * heightScale m * dist x y ≤ dist (f x) (f y) := by
    rw [he hx,he hy]
    exact hlower H F j p x hx y hy
  let X := Tile.parametric b f hK hkH hl
  have hX : F.Models P.height j p b X := ⟨rfl,he⟩
  have hsize : B.a * heightScale m ≤ diam X.T.cell ∧
      diam X.T.cell ≤ B.b * heightScale m := by
    rw [hX.cell_eq]
    exact F.sizes H j p
  have hradius : k * heightScale m * r ≤ physicalInradius X.T.cell :=
    X.inradius_lower hd hr hball hkH hl
      (fun x hx => (hsmooth x (interior_subset hx)).of_le (by norm_num))
  have hpos := (mul_pos hkH hr).trans_le hradius
  refine ⟨X,hX,⟨hpos,?_⟩,hsize,?_,⟨f,hsmooth,fun _ _ => rfl⟩⟩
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
