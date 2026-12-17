import RitzPk.Completion.Public.QualitativeR64PrismMetric

/-!
# A single affine column in a rough annular layer

Work in reference coordinates until the scalar horizontal estimate.
The repeated physical foot determines the vertical slope exactly.
No derivative of the height on the proxy boundary is used.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry FixedFlowHeight QualitativeFlow Set Metric
open scoped NNReal Classical Topology

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {F : SurfaceFacet (P := P) Q m}

local notation "β₀" => FixedGrid.canonicalBasis d
local notation "Δ" => affineBasisHull (FixedGrid.canonicalBasis d)

def columnFoot (p : PrismMap F β₀) (x : E d) :=
  ((Q.mesh m).T F.i).forward (p.param x).1

def ColumnNodes (p : PrismMap F β₀) (u v : E d → ℝ) (a : E d →ᵃ[ℝ] ℝ) : Prop :=
  ∀ i, ((p.param (β₀ i)).2 = 0 ∧ a (β₀ i) = u (columnFoot p (β₀ i))) ∨
    ((p.param (β₀ i)).2 = 1 ∧ a (β₀ i) = v (columnFoot p (β₀ i)))

theorem columnFoot_mem (p : PrismMap F β₀) {x : E d} (hx : x ∈ Δ) :
    columnFoot p x ∈ frontier (P.proxy : Set (E d)) :=
  F.side ⟨_,(p.maps hx).1,rfl⟩

private theorem at_vertex (i : Fin (d+1)) : β₀ i ∈ Δ :=
  subset_convexHull ℝ _ (mem_range_self i)

private theorem foot_ref (p : PrismMap F β₀) {x : E d} (hx : x ∈ Δ) :
    (p.param x).1 ∈ ((Q.mesh m).T F.i).refCell :=
  FixedChart.referenceFace_subset _ _ _ (p.maps hx).1

private theorem foot_dist (p : PrismMap F β₀) {x y : E d} (hx : x ∈ Δ) (hy : y ∈ Δ) :
    dist (columnFoot p x) (columnFoot p y) ≤ Q.b * heightScale m :=
  (dist_le_diam_of_mem ((Q.mesh m).T F.i).compactCell.isBounded
    (((Q.mesh m).T F.i).mapsForward (foot_ref p hx))
    (((Q.mesh m).T F.i).mapsForward (foot_ref p hy))).trans (Q.sizes m F.i).2

private theorem canonical_origin (d : ℕ) : FixedGrid.canonicalBasis d 0 = (0 : E d) := by
  rw [FixedGrid.canonicalBasis,AffineSimplexNormalization.referenceBasis,
    affineEquivImageBasis_apply,chainBasis_apply,chainVertex_zero]
  exact map_zero (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm

/-- Subtract the value at vertex zero, then divide by the layer scale.
The two interpolation levels may have a common arbitrarily large offset. -/
private theorem shifted_bound (p : PrismMap F β₀) (u v : E d → ℝ) (a : E d →ᵃ[ℝ] ℝ)
    {K : ℝ} (hK : 0 < K) {L : ℝ≥0}
    (hu : LipschitzOnWith L u (frontier (P.proxy : Set (E d))))
    (gap : ∀ X ∈ frontier (P.proxy : Set (E d)), heightScale m / K ≤ v X - u X ∧
      v X - u X ≤ K * heightScale m) (hn : ColumnNodes p u v a) :
    ∀ i, |a (β₀ i) - a 0| ≤ (2*K + (L:ℝ)*Q.b) * heightScale m := by
  have hH := heightScale_pos m
  let X i := columnFoot p (β₀ i)
  have hx i : X i ∈ frontier (P.proxy : Set (E d)) := columnFoot_mem p (at_vertex i)
  have he i : dist (a (β₀ i)) (u (X i)) ≤ K * heightScale m := by
    rcases hn i with ⟨_,h⟩ | ⟨_,h⟩
    · rw [h]
      change dist (u (X i)) (u (X i)) ≤ _
      rw [dist_self]
      exact (mul_pos hK hH).le
    · have hi := gap (X i) (hx i)
      rw [h,Real.dist_eq]
      exact (abs_of_nonneg ((div_pos hH hK).le.trans hi.1)).trans_le hi.2
  intro i
  have hl := (hu.dist_le_mul _ (hx i) _ (hx 0)).trans
    (mul_le_mul_of_nonneg_left (foot_dist p (at_vertex i) (at_vertex 0)) L.coe_nonneg)
  rw [← canonical_origin d,← Real.dist_eq]
  apply (dist_triangle _ (u (X i)) _).trans
  apply (add_le_add (he i) (dist_triangle _ (u (X 0)) _)).trans
  rw [dist_comm (u (X 0))]
  exact (add_le_add le_rfl (add_le_add hl (he 0))).trans_eq (by ring)

set_option maxHeartbeats 1500000 in
/-- A uniform physical secant bound and an exact lower bound on vertical
lines. The second Lipschitz hypothesis is retained for the symmetric
two-sheet API. The proof only uses the lower sheet and the gap. -/
theorem column_estimates (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 0 < d) (L : ℝ≥0) {K : ℝ} (hK : 0 < K) :
    ∃ J : ℝ, 0 < J ∧ ∀ {m : ℕ} {F : SurfaceFacet (P := P) Q m}
      (p : PrismMap F β₀) (u v : E d → ℝ) (a : E d →ᵃ[ℝ] ℝ),
      LipschitzOnWith L u (frontier (P.proxy : Set (E d))) →
      LipschitzOnWith L v (frontier (P.proxy : Set (E d))) →
      (∀ X ∈ frontier (P.proxy : Set (E d)), heightScale m / K ≤ v X - u X ∧
        v X - u X ≤ K * heightScale m) →
      ColumnNodes p u v a → ∀ x ∈ Δ, ∀ y ∈ Δ,
      |a x-a y| ≤ J * (dist (columnFoot p x) (columnFoot p y) +
        heightScale m * |(p.param x).2-(p.param y).2|) ∧
      (columnFoot p x = columnFoot p y → (p.param x).2 ≤ (p.param y).2 →
        heightScale m * ((p.param y).2-(p.param x).2) ≤ K * (a y-a x)) := by
  let M := 2*K + (L:ℝ)*Q.b
  have hM : 0 ≤ M := add_nonneg (by positivity) (mul_nonneg L.coe_nonneg Q.b_pos.le)
  obtain ⟨C,hC⟩ := scaled_base_bound Q hd ⟨3*M,by positivity⟩
  let J := max (C:ℝ) K
  refine ⟨J,hK.trans_le (le_max_right _ _),?_⟩
  intro m F p u v a hu _hv gap hn
  let H := heightScale m
  have hH : 0 < H := heightScale_pos m
  let φ : E d →L[ℝ] ℝ := H⁻¹ • a.linear.toContinuousLinearMap
  have hφ (x) : φ x = (a x-a 0)/H := by
    have he : a.linear x = a x-a 0 := by
      simpa only [vsub_eq_sub,sub_zero] using a.linearMap_vsub x (0 : E d)
    change H⁻¹ * a.linear x = _
    rw [he,div_eq_mul_inv,mul_comm]
  have hφv i : |φ (β₀ i)| ≤ M := by
    rw [hφ,abs_div,abs_of_pos hH,div_le_iff₀ hH]
    exact shifted_bound p u v a hK hu gap hn i
  obtain ⟨l,t,_,hl,he⟩ := p.scalar_inverse φ hM hφv
  have rep (x) (hx : x ∈ Δ) :
      a x - a 0 = (l (p.param x).1 + t * (p.param x).2)*H :=
    (div_eq_iff hH.ne').mp ((hφ x).symm.trans (he x hx))
  have sub (x) (hx : x ∈ Δ) (y) (hy : y ∈ Δ) :
      a x-a y = H * (l (p.param x).1-l (p.param y).1) +
        (H*t) * ((p.param x).2-(p.param y).2) := by
    linarith only [rep x hx,rep y hy]
  have same : (p.param (β₀ p.high)).1 = (p.param (β₀ p.low)).1 := by
    rw [p.vertices,p.vertices,p.duplicate]
  have hs : columnFoot p (β₀ p.high) = columnFoot p (β₀ p.low) :=
    congrArg ((Q.mesh m).T F.i).forward same
  have hhi := ((hn p.high).resolve_left (fun h => one_ne_zero (p.upper.symm.trans h.1))).2
  have hlo := ((hn p.low).resolve_right (fun h => zero_ne_one (p.lower.symm.trans h.1))).2
  have slope : H/K ≤ H*t ∧ H*t ≤ K*H := by
    have h := sub _ (at_vertex p.high) _ (at_vertex p.low)
    rw [hhi,hlo,hs,same,p.upper,p.lower,sub_self,mul_zero,zero_add,sub_zero,mul_one] at h
    rw [← h]
    exact gap _ (columnFoot_mem p (at_vertex p.low))
  intro x hx y hy
  constructor
  · have hbase : |H * (l (p.param x).1-l (p.param y).1)| ≤
        (C:ℝ) * dist (columnFoot p x) (columnFoot p y) := by
      rw [abs_mul,abs_of_pos hH,← Real.dist_eq]
      exact hC m F.i l hl _ (foot_ref p hx) _ (foot_ref p hy)
    have hvert : |H*t * ((p.param x).2-(p.param y).2)| ≤
        K * (H * |(p.param x).2-(p.param y).2|) := by
      rw [abs_mul,abs_of_nonneg ((div_pos hH hK).le.trans slope.1),← mul_assoc]
      exact mul_le_mul_of_nonneg_right slope.2 (abs_nonneg _)
    rw [sub x hx y hy,mul_add]
    refine (abs_add_le _ _).trans (add_le_add (hbase.trans ?_) (hvert.trans ?_))
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg hH.le (abs_nonneg _))
  · intro heq htime
    have hf : (p.param x).1 = (p.param y).1 :=
      FixedChart.forward_injOn (Q.mesh m) F.i (foot_ref p hx) (foot_ref p hy) heq
    rw [sub y hy x hx,hf,sub_self,mul_zero,zero_add,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr htime)
    rw [mul_comm K]
    exact (div_le_iff₀ hK).mp slope.1

/-- Affine vanishing on the vertices of an exposed face implies vanishing
on the whole face. Two affine majorants avoid choosing coordinates there. -/
private theorem trace_zero (f r : E d →ᵃ[ℝ] ℝ)
    (hv : ∀ i, (r (β₀ i) = 0 ∧ f (β₀ i) = 0) ∨ r (β₀ i) = 1)
    (x : E d) (hx : x ∈ Δ) (hr : r x = 0) : f x = 0 := by
  let C : ℝ≥0 := Finset.univ.sup (fun i => ‖f (β₀ i)‖₊)
  have hbound (i) : |f (β₀ i)| ≤ (C:ℝ) := by
    rw [← Real.norm_eq_abs]
    exact show ‖f (β₀ i)‖₊ ≤ C from Finset.le_sup (f := fun j => ‖f (β₀ j)‖₊) (Finset.mem_univ i)
  have h (g : E d →ᵃ[ℝ] ℝ) (hg : ∀ i, g (β₀ i) ≤ |f (β₀ i)|) : g x ≤ 0 := by
    let t := g - (C:ℝ) • r
    have ht : Δ ⊆ t ⁻¹' Iic (0:ℝ) := by
      apply convexHull_min _ ((convex_Iic _).affine_preimage t)
      rintro _ ⟨i,rfl⟩
      change g (β₀ i) - (C:ℝ)*r (β₀ i) ≤ 0
      rcases hv i with ⟨h₁,h₂⟩ | h₁
      · rw [h₁,mul_zero,sub_zero]
        exact (hg i).trans_eq (by rw [h₂,abs_zero])
      · rw [h₁,mul_one]
        exact sub_nonpos.mpr ((hg i).trans (hbound i))
    have hy : g x - (C:ℝ)*r x ≤ 0 := ht hx
    rwa [hr,mul_zero,sub_zero] at hy
  have h₁ := h f (fun i => le_abs_self _)
  have h₂ : -f x ≤ 0 := h (-f) (fun i => neg_le_abs _)
  exact le_antisymm h₁ (neg_nonpos.mp h₂)

namespace ColumnNodes

variable {p : PrismMap F (FixedGrid.canonicalBasis d)} {a : E d →ᵃ[ℝ] ℝ} {u v : E d → ℝ}

theorem bottom (hn : ColumnNodes p u v a) (l : E d →ᵃ[ℝ] ℝ)
    (hl : ∀ z ∈ (Q.mesh m).referenceFace F.i F.s, u (((Q.mesh m).T F.i).forward z) = l z)
    (x : E d) (hx : x ∈ Δ) (ht : (p.param x).2 = 0) :
    a x = u (columnFoot p x) := by
  let r := (LinearMap.snd ℝ (E d) ℝ).toAffineMap.comp p.param
  let f := a - l.comp p.toProjectedMap.foot
  have he (y) (hy : y ∈ Δ) : f y = a y - u (columnFoot p y) :=
    congrArg (a y - ·) (hl _ (p.maps hy).1).symm
  apply sub_eq_zero.mp
  rw [← he x hx]
  apply trace_zero f r _ x hx ht
  intro i
  rcases hn i with ⟨hi,ha⟩ | ⟨hi,_⟩
  · exact Or.inl ⟨hi,(he _ (at_vertex i)).trans (sub_eq_zero.mpr ha)⟩
  · exact Or.inr hi

theorem top (hn : ColumnNodes p u v a) (l : E d →ᵃ[ℝ] ℝ)
    (hl : ∀ z ∈ (Q.mesh m).referenceFace F.i F.s, v (((Q.mesh m).T F.i).forward z) = l z)
    (x : E d) (hx : x ∈ Δ) (ht : (p.param x).2 = 1) :
    a x = v (columnFoot p x) := by
  let r := AffineMap.const ℝ (E d) (1:ℝ) -
    (LinearMap.snd ℝ (E d) ℝ).toAffineMap.comp p.param
  let f := a - l.comp p.toProjectedMap.foot
  have he (y) (hy : y ∈ Δ) : f y = a y - v (columnFoot p y) :=
    congrArg (a y - ·) (hl _ (p.maps hy).1).symm
  apply sub_eq_zero.mp
  rw [← he x hx]
  have hr : r x = 0 := sub_eq_zero.mpr ht.symm
  apply trace_zero f r _ x hx hr
  intro i
  rcases hn i with ⟨hi,_⟩ | ⟨hi,ha⟩
  · right
    change 1 - (p.param (β₀ i)).2 = 1
    rw [hi,sub_zero]
  · exact Or.inl ⟨sub_eq_zero.mpr hi.symm,(he _ (at_vertex i)).trans (sub_eq_zero.mpr ha)⟩

end ColumnNodes
end RitzPk.Completion.Public.Annular
