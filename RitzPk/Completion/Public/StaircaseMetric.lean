import RitzPk.Completion.Public.PhysicalStaircase
import RitzPk.Completion.Geometry.PrismProxyNodal

/-!
# A lower metric estimate on a fixed reference simplex

Solve for the scalar affine coordinates of an inverse staircase map
using only a jump at its pivot and one affine function on the base.
The old physical inball controls the base slope. This bypasses any
bound on the aspect ratio of a supplied fine reference chart.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry Set Metric
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {m : ℕ} {u : E d → ℝ} {L : ℝ≥0}

private theorem scalar_parent (Q : SurfaceP1Hierarchy P.proxy)
    (m : ℕ) (i : Fin (Q.mesh m).n) (l : E d →ᵃ[ℝ] ℝ) :
    ∃ a : E d →ᵃ[ℝ] ℝ, ∀ x ∈ ((Q.mesh m).T i).refCell,
      l x = a ((Q.initial.mesh.T ((Q.unchanged m).parent i)).inverse
        (((Q.mesh m).T i).forward x)) := by
  let N := Q.mesh m
  let S := Q.unchanged m
  have hi : (interior (N.T i).refCell).Nonempty := by
    rw [← FixedChart.referenceBasis_hull N i]
    exact affineBasisHull_interior_nonempty _
  have hinj : InjOn (S.reference i) (N.T i).refCell := by
    intro x hx y hy hxy
    apply FixedChart.forward_injOn N i hx hy
    rw [S.forwardIdentity i hx,S.forwardIdentity i hy,Function.comp_apply,
      Function.comp_apply,hxy]
  have hbij : BijOn (S.reference i) (N.T i).refCell
      (S.reference i '' (N.T i).refCell) :=
    ⟨fun _ hx => mem_image_of_mem _ hx,hinj,fun _ hx => hx⟩
  obtain ⟨e,he,_⟩ := Host.affineEquivalence_of_reference_bijOn _ _ hi _ hbij
  refine ⟨l.comp e.symm.toAffineMap,?_⟩
  intro x hx
  have hr : (Q.initial.mesh.T (S.parent i)).inverse ((N.T i).forward x) = e x := by
    change _ = e.toAffineMap x
    rw [he,S.forwardIdentity i hx,Function.comp_apply]
    exact (Q.initial.mesh.T (S.parent i)).leftInverse (S.referenceInto i hx)
  change l x = l (e.symm ((Q.initial.mesh.T (S.parent i)).inverse ((N.T i).forward x)))
  rw [hr,e.symm_apply_apply]

/-- A scalar affine function bounded by W at the vertices of the ordered
fine cell has physical slope at most K/H, uniformly in its index. -/
theorem scaled_base_bound (Q : SurfaceP1Hierarchy P.proxy) (hd : 0 < d) (W : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ (m : ℕ) (i : Fin (Q.mesh m).n) (a : E d →ᵃ[ℝ] ℝ),
      (∀ j, |a (FixedChart.orderedReferenceBasis (Q.mesh m) i j)| ≤ (W:ℝ)) →
      ∀ x ∈ ((Q.mesh m).T i).refCell, ∀ y ∈ ((Q.mesh m).T i).refCell,
        heightScale m * dist (a x) (a y) ≤ (K:ℝ) *
          dist (((Q.mesh m).T i).forward x) (((Q.mesh m).T i).forward y) := by
  let J : ℝ≥0 := ⟨(W:ℝ)/Q.a,div_nonneg W.coe_nonneg Q.a_pos.le⟩
  choose K hK using fun i =>
    SurfaceParent.chart_bound hd Q.initial.toFixedRealization i Q.shape_pos J
  refine ⟨Finset.univ.sup K,?_⟩
  intro m i a ha x hx y hy
  let N := Q.mesh m
  let S := Q.unchanged m
  let T := N.T i
  let T₀ := Q.initial.mesh.T (S.parent i)
  obtain ⟨l,hl⟩ := scalar_parent Q m i a
  let g := (heightScale m) • l
  have hg (v : E d) (hv : v ∈ T.refCell) :
      g (T₀.inverse (T.forward v)) = heightScale m * a v := by
    change heightScale m * l (T₀.inverse (T.forward v)) = _
    rw [hl v hv]
  have hbound : a '' T.refCell ⊆ Icc (-(W:ℝ)) (W:ℝ) := by
    change a '' (N.T i).refCell ⊆ _
    rw [N.refSimplex i,← FixedChart.orderedReferenceBasis_range N i,a.image_convexHull]
    apply convexHull_min _ (convex_Icc _ _)
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    exact abs_le.mp (ha v)
  have hs (v : E d) (hv : v ∈ T.cell) :
      |g (T₀.inverse v)| ≤ (J:ℝ)*diam T.cell := by
    have h := hg (T.inverse v) (T.mapsInverse hv)
    rw [T.rightInverse hv] at h
    rw [h,abs_mul,abs_of_pos (heightScale_pos m)]
    calc
      _ ≤ heightScale m*(W:ℝ) := mul_le_mul_of_nonneg_left
        (abs_le.mpr (hbound (mem_image_of_mem _ (T.mapsInverse hv)))) (heightScale_pos m).le
      _ = (J:ℝ)*(Q.a*heightScale m) := by
        change _ = (W:ℝ)/Q.a*(Q.a*heightScale m)
        rw [← mul_assoc,div_mul_cancel₀ _ Q.a_pos.ne',mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Q.sizes m i).1 J.coe_nonneg
  have ho (v : E d) (hv : v ∈ T.cell) (w : E d) (hw : w ∈ T.cell) :
      dist (g (T₀.inverse v)) (g (T₀.inverse w)) ≤ 2*(J:ℝ)*diam T.cell := by
    rw [Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith only [hs v hv,hs w hw])
  have hh := hK (S.parent i) T.cell g ((S.subdivision 1).subset i)
    ((N.interiorsNonempty i).mono interior_subset) (Q.shapes m i).1 (Q.shapes m i).2 ho
  have hle : K (S.parent i) ≤ Finset.univ.sup K := Finset.le_sup (Finset.mem_univ _)
  have hz := (hh.weaken hle).dist_le_mul _ (T.mapsForward hx) _ (T.mapsForward hy)
  change dist (g (T₀.inverse (T.forward x))) (g (T₀.inverse (T.forward y))) ≤ _ at hz
  rw [hg x hx,hg y hy,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (heightScale_pos m)] at hz
  rw [Real.dist_eq]
  exact hz

namespace SurfaceFacet
variable (F : SurfaceFacet (P := P) Q m)

def perm : F.Idx ≃ F.s where
  toFun a := ⟨FixedChart.physicalVertexPermutation (Q.mesh m) F.i a.val,a.property⟩
  invFun a := ⟨(FixedChart.physicalVertexPermutation (Q.mesh m) F.i).symm a.val,by
    rw [Equiv.apply_symm_apply]; exact a.property⟩
  left_inv a := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv a := Subtype.ext (Equiv.apply_symm_apply _ _)

def labels : Fin (d+1) ≃ Option F.Idx :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_option,Fintype.card_congr F.perm,Fintype.card_coe,F.card])

def param (p : F.Idx) (b : AffineBasis (Fin (d+1)) ℝ (E d)) : E d →ᵃ[ℝ] E d × ℝ :=
  nodal b (Staircase.vertex F.base p ∘ F.labels)

theorem param_image (p : F.Idx) (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    F.param p b '' convexHull ℝ (range b) = F.simplex p := by
  rw [(F.param p b).image_convexHull,← range_comp]
  have he : F.param p b ∘ b = Staircase.vertex F.base p ∘ F.labels := by
    funext i
    exact nodal_vertex _ _ _
  rw [he,F.labels.surjective.range_comp]
  rfl

theorem param_mem (p : F.Idx) (b : AffineBasis (Fin (d+1)) ℝ (E d))
    {x : E d} (hx : x ∈ convexHull ℝ (range b)) : F.param p b x ∈ F.product := by
  apply F.sub p
  rw [← F.param_image p b]
  exact mem_image_of_mem _ hx

/-- A scalar label on every staircase vertex has a unique vertical
jump. Subtract the jump at the upper vertices, set unused coordinates
to zero and interpolate the remaining base values. -/
theorem inverse_scalar (p : F.Idx) (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (φ : E d →L[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M) (hv : ∀ i, |φ (b i)| ≤ M) :
    ∃ l : E d →ᵃ[ℝ] ℝ, ∃ t : ℝ, |t| ≤ 2*M ∧
      (∀ i, |l (FixedChart.orderedReferenceBasis (Q.mesh m) F.i i)| ≤ 3*M) ∧
      ∀ x ∈ convexHull ℝ (range b), φ x = l (F.param p b x).1 + t*(F.param p b x).2 := by
  let y := fun j => φ (b (F.labels.symm j))
  let t := y none - y (some p)
  have hy (j) : |y j| ≤ M := hv _
  have ht : |t| ≤ 2*M :=
    (abs_sub _ _).trans (by linarith only [hy none,hy (some p)])
  let v := fun i : Fin (d+1) =>
    if h : FixedChart.physicalVertexPermutation (Q.mesh m) F.i i ∈ F.s then
      y (some ⟨i,h⟩) - if i < p.val then t else 0
    else 0
  let l := nodal (FixedChart.orderedReferenceBasis (Q.mesh m) F.i) v
  have hv' (i : Fin (d+1)) : |v i| ≤ 3*M := by
    unfold v
    split
    next hi =>
      apply (abs_sub _ _).trans
      split
      · linarith only [hy (some ⟨i,hi⟩),ht]
      · rw [abs_zero]; linarith only [hy (some ⟨i,hi⟩),hM]
    next => rw [abs_zero]; positivity
  refine ⟨l,t,ht,fun i => ?_,?_⟩
  · unfold l
    rw [nodal_vertex]
    exact hv' i
  have hl (i : F.Idx) : l (F.base i) = y (some i) - if i < p then t else 0 := by
    unfold l base
    rw [nodal_vertex]
    unfold v
    rw [dif_pos i.property]
    rfl
  let a : E d × ℝ →ᵃ[ℝ] ℝ :=
    l.comp (LinearMap.fst ℝ (E d) ℝ).toAffineMap +
      t • (LinearMap.snd ℝ (E d) ℝ).toAffineMap
  have he (j : Option F.Idx) : a (Staircase.vertex F.base p j) = y j := by
    cases j with
    | none =>
      change l (F.base p) + t*1 = y none
      rw [hl,if_neg (lt_irrefl _),sub_zero,mul_one]
      unfold t
      ring
    | some i =>
      change l (F.base i) + t * (if i < p then 1 else 0) = y (some i)
      rw [hl]
      split <;> ring
  have heq : EqOn φ.toLinearMap.toAffineMap (a.comp (F.param p b)) (convexHull ℝ (range b)) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨i,rfl⟩
    change φ (b i) = a (F.param p b (b i))
    rw [param,nodal_vertex,Function.comp_apply,he]
    unfold y
    rw [Equiv.symm_apply_apply]
  exact fun _ hx => heq hx

/-- Physical lower bound. The reference basis b is fixed once for all
products and all pivot orders in the given dimension. -/
theorem uniform_lower_tube (Q : SurfaceP1Hierarchy P.proxy) (hd : 0 < d) (L : ℝ≥0)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ k : ℝ, 0 < k ∧ ∀ {m : ℕ} {u : E d → ℝ}, P.TubeHeight u L →
      ∀ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx),
      ∀ x ∈ convexHull ℝ (range b), ∀ y ∈ convexHull ℝ (range b),
        (k * heightScale m) * dist x y ≤
          dist (F.chart u j (F.param p b x)) (F.chart u j (F.param p b y)) := by
  let M : ℝ≥0 := Finset.univ.sup (fun i => ‖b i‖₊)
  have hM (i) : ‖b i‖ ≤ (M:ℝ) := show ‖b i‖₊ ≤ M from Finset.le_sup (f := fun j => ‖b j‖₊) (Finset.mem_univ i)
  obtain ⟨K,hK⟩ := scaled_base_bound Q hd (3*M)
  let D := (K:ℝ)+2*(M:ℝ)+1
  have hD : 0 < D := by unfold D; positivity
  have hN := P.normalizedConstant_pos L
  have hc : 0 < D*P.normalizedConstant L := mul_pos hD hN
  refine ⟨1/(D*P.normalizedConstant L),div_pos one_pos hc,?_⟩
  intro m u H F j p x hx y hy
  by_cases hxy : x = y
  · subst y
    simp
  obtain ⟨φ,hφ,hφ'⟩ := PrismProxy.norming_projection (η := 1) one_pos (sub_ne_zero.mpr hxy)
  have hv (i) : |φ (b i)| ≤ (M:ℝ) := by
    have h := hφ' (b i) 0
    rw [one_mul,map_zero,dist_zero_right,dist_zero_right,Real.norm_eq_abs] at h
    exact h.trans (hM i)
  obtain ⟨l,t,ht,hl,he⟩ := F.inverse_scalar p b φ M.coe_nonneg hv
  let X := F.param p b x
  let Y := F.param p b y
  have hX : X ∈ F.product := F.param_mem p b hx
  have hY : Y ∈ F.product := F.param_mem p b hy
  let R := dist (F.place j X) (F.place j Y)
  have hr : 0 ≤ R := dist_nonneg
  have ha : heightScale m * |l X.1-l Y.1| ≤ (K:ℝ)*R := by
    rw [← Real.dist_eq]
    refine (hK m F.i l (by simpa using hl)
      _ (FixedChart.referenceFace_subset _ _ _ hX.1)
      _ (FixedChart.referenceFace_subset _ _ _ hY.1)).trans ?_
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    unfold R
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have htime : heightScale m * |X.2-Y.2| ≤ R := by
    unfold R
    rw [Prod.dist_eq]
    apply le_trans _ (le_max_right _ _)
    change _ ≤ dist (dyadicTime m j.val + X.2*heightScale m)
      (dyadicTime m j.val + Y.2*heightScale m)
    rw [dist_add_left,Real.dist_eq,← sub_mul,abs_mul,abs_of_pos (heightScale_pos m),mul_comm]
  have hb : heightScale m * |t*(X.2-Y.2)| ≤ 2*(M:ℝ)*R := by
    rw [abs_mul,mul_left_comm]
    exact mul_le_mul ht htime (mul_nonneg (heightScale_pos m).le (abs_nonneg _)) (by positivity)
  have hdis : dist x y = (l X.1-l Y.1) + t*(X.2-Y.2) := by
    rw [dist_eq_norm,← hφ,one_mul,map_sub,he x hx,he y hy]
    change l X.1 + t * X.2 - (l Y.1 + t * Y.2) = _
    ring
  have hsum : heightScale m * dist x y ≤ D * R := by
    have ht' := (le_abs_self (t*(X.2-Y.2)))
    have hl' := le_abs_self (l X.1-l Y.1)
    rw [hdis,mul_add]
    apply (add_le_add (mul_le_mul_of_nonneg_left hl' (heightScale_pos m).le)
       (mul_le_mul_of_nonneg_left ht' (heightScale_pos m).le)).trans
    unfold D
    simp only [add_mul,one_mul]
    linarith only [ha,hb,hr]
  have hpair := (H.normalized_metric _ (P.normalized_layer_subset m j (F.layer j hX))
    _ (P.normalized_layer_subset m j (F.layer j hY))).1
  have h := hsum.trans (mul_le_mul_of_nonneg_left hpair hD.le)
  rw [← mul_assoc] at h
  rw [mul_assoc,one_div,inv_mul_eq_div,div_le_iff₀ hc,mul_comm _ (D*P.normalizedConstant L)]
  exact h

theorem uniform_lower (Q : SurfaceP1Hierarchy P.proxy) (hd : 0 < d) (L : ℝ≥0)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) :
    ∃ k : ℝ, 0 < k ∧ ∀ {m : ℕ} {u : E d → ℝ}, P.ShortHeight u L →
      ∀ (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx),
      ∀ x ∈ convexHull ℝ (range b), ∀ y ∈ convexHull ℝ (range b),
        (k * heightScale m) * dist x y ≤
          dist (F.chart u j (F.param p b x)) (F.chart u j (F.param p b y)) := by
  obtain ⟨k,hk,h⟩ := uniform_lower_tube (P := P) Q hd L b
  exact ⟨k,hk,fun H => h H.tubeHeight⟩

end SurfaceFacet
end RitzPk.Completion.Public.FixedFlowHeight
