import RitzPk.Completion.Public.QualitativeR63Wide
import RitzPk.Completion.Public.QualitativeR63Height
import RitzPk.Completion.Public.FacetAtlas
import RitzPk.Completion.Public.TrueHeightTiles
import RitzPk.Completion.Geometry.SmallAffineChart

/-!
# The actual late staircase charts in the Lipschitz case

A polynomial height may overshoot the maximum of the sampled heights.
Use the unused half of the upper flow margin. Keep the height and the
scaled time in different slots of the smooth outer map, since their
product need not have degree q.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry PolynomialHistory.NodalImage
open FixedFlowHeight FixedFlowHeight.SurfaceFacet
open scoped NNReal Classical Topology

variable {d m q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

private def baseTime (v : E d →ᵃ[ℝ] E d) (t : E d →ᵃ[ℝ] ℝ) :
    E d →ᵃ[ℝ] (E d × ℝ × ℝ) where
  toFun x := (v x,t x,0)
  linear := v.linear.prod (t.linear.prod 0)
  map_vadd' x w := Prod.ext (v.map_vadd x w)
    (Prod.ext (t.map_vadd x w) (by simp))

/-- The output records the zero last slot of the affine part.
Only the evaluation on one closed raw simplex is asserted. -/
theorem projected_slots (F : SurfaceFacet (P := P) Q m) {b : AffineBasis (Fin (d+1)) ℝ (E d)}
    (p : ProjectedMap F b) (j : Fin (2^m)) :
    ∃ z : Q.Flag, ∃ T : E d →ᵃ[ℝ] (E d × ℝ × ℝ),
      (∀ x ∈ affineBasisHull b, ∀ y ∈ affineBasisHull b,
        dist (T x) (T y) ≤ (trueCost Q : ℝ)*heightScale m) ∧
      ∀ x ∈ affineBasisHull b, (T x).1 ∈ Q.patch z ∧
        (T x).2.1 ∈ Icc (0:ℝ) 1 ∧ (T x).2.2 = 0 ∧
        ((Q.initial.mesh.T z.val.1).forward (T x).1,(T x).2.1) =
          F.place j (p.param x) := by
  let D := (Q.mesh m).referenceFace F.i F.s
  let S := convexHull ℝ (range b)
  let g := ((Q.mesh m).T F.i).forward
  let v := (LinearMap.fst ℝ (E d) ℝ).toAffineMap.comp (p.param)
  let w := (LinearMap.snd ℝ (E d) ℝ).toAffineMap.comp (p.param)
  let t := AffineMap.const ℝ (E d) (dyadicTime m j.val) + (heightScale m) • w
  have hv {x : E d} (hx : x ∈ S) : v x ∈ D := (p.maps hx).1
  have hw {x : E d} (hx : x ∈ S) : w x ∈ Icc (0:ℝ) 1 := (p.maps hx).2
  have ht (x : E d) : t x = (F.place j (p.param x)).2 := by
    change dyadicTime m j.val + heightScale m * (p.param x).2 =
      dyadicTime m j.val + (p.param x).2 * heightScale m
    rw [mul_comm (heightScale m)]
  have hn : D.Nonempty :=
    ⟨v (b 0),hv (subset_convexHull ℝ _ (mem_range_self _))⟩
  obtain ⟨i,s,hside₀,A,hA,hg⟩ := Q.macro_owner m F.i F.s F.side hn
  let z : Q.Flag := ⟨(i,s),hside₀⟩
  let T := baseTime (A.comp v) t
  refine ⟨z,T,?_,?_⟩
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
    change dist (A (v x),t x,(0:ℝ)) (A (v y),t y,(0:ℝ)) ≤ max Q.macroScale 1 * heightScale m
    simp only [Prod.dist_eq,dist_self,max_eq_left (dist_nonneg : 0 ≤ dist (t x) (t y))]
    have hp := (heightScale_pos m).le
    exact max_le (h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp))
      (h₂.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp))
  · intro x hx
    refine ⟨hA (hv hx),?_,rfl,Prod.ext (hg (hv hx)) (ht x)⟩
    change t x ∈ Icc (0:ℝ) 1
    rw [ht]
    exact (P.normalized_layer_subset m j (F.layer j (p.maps hx))).2

theorem base_slots (F : SurfaceFacet (P := P) Q m) (p : F.Idx)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (j : Fin (2^m)) :
    ∃ z : Q.Flag, ∃ T : E d →ᵃ[ℝ] (E d × ℝ × ℝ),
      (∀ x ∈ affineBasisHull b, ∀ y ∈ affineBasisHull b,
        dist (T x) (T y) ≤ (trueCost Q : ℝ)*heightScale m) ∧
      ∀ x ∈ affineBasisHull b, (T x).1 ∈ Q.patch z ∧
        (T x).2.1 ∈ Icc (0:ℝ) 1 ∧ (T x).2.2 = 0 ∧
        ((Q.initial.mesh.T z.val.1).forward (T x).1,(T x).2.1) =
          F.place j (F.param p b x) :=
  projected_slots F (ProjectedMap.standard F p b j) j

local notation "Δ" => affineBasisHull (FixedGrid.canonicalBasis d)
local notation "Z" => (E d × ℝ × ℝ)

private theorem one_slot (hq : 0 < q) (T : E d →ᵃ[ℝ] Z)
    {w : E d → ℝ} (hw : w ∈ totalDegreeSpace d q) (L : Z →L[ℝ] ℝ) :
    (fun x => L (T x + w x • ((0 : E d),(0 : ℝ),(1 : ℝ)))) ∈ totalDegreeSpace d q := by
  let u := L.toLinearMap.toAffineMap.comp T
  have he : (fun x => L (T x + w x • ((0 : E d),(0 : ℝ),(1 : ℝ)))) =
      (fun x => u x) + L (0,0,1) • w := by
    funext x
    rw [map_add,map_smul,smul_eq_mul,mul_comm (w x)]
    rfl
  rw [he]
  exact (totalDegreeSpace d q).add_mem
    (totalDegreeSpace_mono hq (affineMap_mem_totalDegree_one u))
    ((totalDegreeSpace d q).smul_mem _ hw)

set_option maxHeartbeats 4000000 in
theorem projected_secants (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 0 < d) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ (F : SurfaceFacet (P := P) Q m) (p : ProjectedMap F (FixedGrid.canonicalBasis d)) (j : Fin (2^m)),
      let b := FixedGrid.canonicalBasis d
      let e := fun x => interp b q (p.original j) x - p.model j q x
      ∀ x ∈ Δ, ∀ y ∈ Δ, dist (e x) (e y) ≤ C * heightScale m ^ 2 * dist x y := by
  let b := FixedGrid.canonicalBasis d
  let W := wider P
  obtain ⟨K,hK⟩ := W.atlas_uniform Q
  obtain ⟨B,hB,hheight⟩ := projected_bounds P Q hd hq
  obtain ⟨z,hz⟩ := affineBasisHull_interior_nonempty b
  obtain ⟨r,hr,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hz)
  let D := (trueCost Q:ℝ)
  let M := D/r+B
  let R := 1 + diam Δ
  let A := M + (K:ℝ)*(M*R+M*R)
  have hD : 0 ≤ D := (trueCost Q).coe_nonneg
  have hM : 0 < M := add_pos_of_nonneg_of_pos (div_nonneg hD hr.le) hB
  have hR : 0 < R := add_pos_of_pos_of_nonneg zero_lt_one diam_nonneg
  have htop : 0 ≤ (K:ℝ)*(M*R+M*R) := by positivity
  have hA : 0 < A := add_pos_of_pos_of_nonneg hM htop
  obtain ⟨C,hC,applyGraph⟩ := composition_secants (V := Z) (d := d) hq hA
  refine ⟨C,hC,?_⟩
  filter_upwards [hheight] with m hm
  intro F p j
  let H := heightScale m
  have hH : 0 < H := heightScale_pos m
  obtain ⟨a,T,ht,hs⟩ := projected_slots F p j
  let w := p.height q
  let u : Z := (0,0,1)
  let v := fun x => T x + w x • u
  let G := W.atlasMap Q a
  have he (x) (hx : x ∈ Δ) : v x = ((T x).1,(T x).2.1,w x) := by
    ext <;> simp [v,u,(hs x hx).2.2.1]
  have heq (x) (hx : x ∈ Δ) : G (v x) = p.model j q x := by
    unfold G
    rw [he x hx,W.atlas_eval Q a _ (hs x hx).1]
    have h₁ : (Q.initial.mesh.T a.val.1).forward (T x).1 =
        (F.place j (p.param x)).1 := congrArg Prod.fst (hs x hx).2.2.2
    have h₂ : (T x).2.1 = (F.place j (p.param x)).2 :=
      congrArg Prod.snd (hs x hx).2.2.2
    rw [h₁,h₂]
    rfl
  have hT : ‖T.linear.toContinuousLinearMap‖ ≤ D/r*H := by
    rw [div_mul_eq_mul_div]
    exact Prism.affine_linear_norm_of_oscillation T hr (mul_nonneg hD hH.le) hball ht
  have hl (x) (hx : x ∈ Δ) (y) (hy : y ∈ Δ) :
      dist (v x) (v y) ≤ M*H*dist x y := by
    have htx : dist (T x) (T y) ≤ D/r*H*dist x y := by
      have he' : T.linear.toContinuousLinearMap (x-y) = T x - T y := T.linearMap_vsub x y
      rw [dist_eq_norm,← he',dist_eq_norm]
      exact (T.linear.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
    have hu : ‖u‖ = 1 := by simp [u,Prod.norm_def]
    have hw : dist (w x • u) (w y • u) ≤ B*H*dist x y := by
      rw [dist_eq_norm,← sub_smul,norm_smul,hu,mul_one,← dist_eq_norm]
      exact (hm F p j x hx).2.2.2 y hy
    exact (dist_add_add_le _ _ _ _).trans ((add_le_add htx hw).trans_eq (by unfold M; ring))
  let S := W.atlasBox Q a ∩ closedBall (v z) (M*H*R)
  have hmap : MapsTo v Δ S := by
    intro x hx
    constructor
    · rw [he x hx]
      exact ⟨(hs x hx).1,(hs x hx).2.1,(hm F p j x hx).1.le,(hm F p j x hx).2.1.le⟩
    · exact mem_closedBall.mpr ((hl x hx z (interior_subset hz)).trans
        (mul_le_mul_of_nonneg_left
          ((dist_le_diam_of_mem (affineBasisHull_isCompact b).isBounded hx (interior_subset hz)).trans
            (le_add_of_nonneg_left zero_le_one)) (mul_pos hM hH).le))
  have ho (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ‖fderiv ℝ G x - fderiv ℝ G y‖ ≤ A * H := by
    rw [← dist_eq_norm]
    apply ((hK a).2.dist_le_mul x hx.1 y hy.1).trans
    have hxy := (dist_triangle x (v z) y).trans
      (add_le_add (mem_closedBall.mp hx.2) ((dist_comm _ _).trans_le (mem_closedBall.mp hy.2)))
    apply (mul_le_mul_of_nonneg_left hxy K.coe_nonneg).trans
    calc
      _ = (K:ℝ)*(M*R+M*R)*H := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM.le) hH.le
  have hv := applyGraph H hH S G v (one_slot hq T (p.degree q))
    hmap ((W.atlas_convex Q a).inter (convex_closedBall _ _))
    (fun x hx => ((hK a).1 x hx.1).differentiableAt (by norm_num)) ho
    (fun x hx y hy => (hl x hx y hy).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right htop) hH.le) dist_nonneg))
  have hi : interp b q (G ∘ v) = interp b q (p.original j) := by
    refine interp_congr b _ _ ?_
    intro i
    exact (heq _ (latticeNode_mem b hq i)).trans (p.model_node j hq i)
  intro _ _ x hx y hy
  have h := hv x hx y hy
  rw [hi,heq x hx,heq y hy] at h
  exact h

theorem staircase_secants (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 0 < d) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      ∀ (F : SurfaceFacet (P := P) Q m) (p : F.Idx) (j : Fin (2^m)),
      let b := FixedGrid.canonicalBasis d
      let e := fun x => interp b q (exactChart F p b j) x - middle F p b j q x
      ∀ x ∈ Δ, ∀ y ∈ Δ, dist (e x) (e y) ≤ C * heightScale m ^ 2 * dist x y := by
  obtain ⟨C,hC,h⟩ := projected_secants P Q hd hq
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with m hm
  exact fun F p j => hm F (ProjectedMap.standard F p (FixedGrid.canonicalBasis d) j) j

end RitzPk.Completion.Public.QualitativeFlow
