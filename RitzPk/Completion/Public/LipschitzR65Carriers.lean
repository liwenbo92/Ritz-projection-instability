import RitzPk.Completion.Public.LipschitzR65Supply

/-!
# Closed columns and scalar interpolation in physical coordinates

The values on an entire grid are assembled only once. On a cut, pulling
this value back to the canonical basis gives the affine scalar with the
two prescribed endpoint sheets. Thus traces on overlaps are literal.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry FixedFlowHeight QualitativeFlow PersistentReference
open scoped NNReal Classical Topology

variable {d m a b : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

local notation "β₀" => FixedGrid.canonicalBasis d
local notation "Δ" => affineBasisHull (FixedGrid.canonicalBasis d)

theorem on_raw (R : FixedRealization Ω) (g : E d → ℝ) (i : Fin R.mesh.n)
    (x : E d) (hx : x ∈ (R.mesh.T i).refCell) :
    CompatibleNodal.interpolant R.mesh g ((R.mesh.T i).forward x) =
      CompatibleNodal.referencePiece R.mesh g i x := by
  rw [CompatibleNodal.interpolant_on_cell R g i ((R.mesh.T i).mapsForward hx),
    CompatibleNodal.piece,Function.comp_apply,(R.mesh.T i).leftInverse hx]

namespace Cut
variable (c : Cut P Q m)

theorem closed : IsClosed c.carrier := by
  apply IsCompact.isClosed
  change IsCompact (c.place '' Δ)
  apply (affineBasisHull_isCompact β₀).image_of_continuousOn
  have hf : ContinuousOn (columnFoot c.p) Δ :=
    ((Q.mesh m).T c.F.i).forwardCont.comp
      c.p.toProjectedMap.foot.continuous_of_finiteDimensional.continuousOn
      (fun _ hx => FixedChart.referenceFace_subset _ _ _ (c.p.maps hx).1)
  have ht : Continuous (fun x => dyadicTime m c.j.val + (c.p.param x).2 * heightScale m) :=
    continuous_const.add (c.p.param.continuous_of_finiteDimensional.snd.mul continuous_const)
  exact hf.prodMk ht.continuousOn

theorem range_time {x : E d} (hx : x ∈ Δ) (ha : a ≤ c.j.val) (hb : c.j.val < b) :
    (c.place x).2 ∈ Icc (dyadicTime m a) (dyadicTime m b) :=
  ⟨((dyadicTime_strict m).monotone ha).trans (c.layer hx).2.1,
    (c.layer hx).2.2.trans ((dyadicTime_strict m).monotone hb)⟩

theorem start {x : E d} (hx : x ∈ Δ) (ha : a ≤ c.j.val)
    (he : (c.place x).2 = dyadicTime m a) :
    c.j.val = a ∧ (c.p.param x).2 = 0 := by
  have h : dyadicTime m c.j.val ≤ (c.place x).2 := (c.layer hx).2.1
  rw [he] at h
  have hj := le_antisymm ((dyadicTime_strict m).le_iff_le.mp h) ha
  change dyadicTime m c.j.val + (c.p.param x).2 * heightScale m = _ at he
  rw [hj] at he
  have hz : (c.p.param x).2 * heightScale m = 0 :=
    add_left_cancel (he.trans (add_zero _).symm)
  exact ⟨hj,(mul_eq_zero.mp hz).resolve_right (heightScale_pos m).ne'⟩

theorem finish_time {x : E d} (hx : x ∈ Δ) (hb : c.j.val < b)
    (he : (c.place x).2 = dyadicTime m b) :
    c.j.val+1 = b ∧ (c.p.param x).2 = 1 := by
  have h : (c.place x).2 ≤ dyadicTime m (c.j.val+1) := (c.layer hx).2.2
  rw [he] at h
  have hj := le_antisymm (show c.j.val+1 ≤ b from hb) ((dyadicTime_strict m).le_iff_le.mp h)
  change dyadicTime m c.j.val + (c.p.param x).2 * heightScale m = _ at he
  rw [← hj,dyadicTime_step] at he
  exact ⟨hj,mul_right_cancel₀ (heightScale_pos m).ne'
    ((add_left_cancel he).trans (one_mul _).symm)⟩

end Cut

namespace Cutting
variable (W : Cutting P Q m)

def active (a b : ℕ) (i : Fin W.n) :=
  if a ≤ (W.c i).j.val ∧ (W.c i).j.val < b then (W.c i).carrier else ∅

theorem closed (i : Fin W.n) : IsClosed (W.active a b i) := by
  unfold active
  split
  · exact (W.c i).closed
  exact isClosed_empty

theorem active_mem {i : Fin W.n} {z : E d × ℝ} (hz : z ∈ W.active a b i) :
    a ≤ (W.c i).j.val ∧ (W.c i).j.val < b ∧ z ∈ (W.c i).carrier := by
  unfold active at hz
  split at hz
  · next h => exact ⟨h.1,h.2,hz⟩
  exact False.elim hz

theorem covers (hab : a < b) (hb : b ≤ 2^m) :
    frontier (P.proxy : Set (E d)) ×ˢ Icc (dyadicTime m a) (dyadicTime m b) ⊆
      ⋃ i, W.active a b i := by
  rintro ⟨p,t⟩ ⟨hp,ht⟩
  have hh := (dyadicTime_strict m) hab
  have hc : IsClosed ((fun s => (p,s)) ⁻¹' ⋃ i, W.active a b i) :=
    (isClosed_iUnion_of_finite (W.closed (a := a) (b := b))).preimage
      (continuous_const.prodMk continuous_id)
  change t ∈ (fun s => (p,s)) ⁻¹' ⋃ i, W.active a b i
  change t ∈ Icc (dyadicTime m a) (dyadicTime m b) at ht
  rw [← closure_Ioo hh.ne] at ht
  refine closure_minimal ?_ hc ht
  intro s hs
  have hy : (p,s) ∈ P.normalizedCylinder :=
    ⟨hp,(mul_nonneg (Nat.cast_nonneg a) (heightScale_pos m).le).trans hs.1.le,
      hs.2.le.trans (((dyadicTime_strict m).monotone hb).trans_eq (dyadicTime_end m))⟩
  obtain ⟨i,x,hx,he⟩ := mem_iUnion.mp (W.cover hy)
  have h : ((W.c i).place x).2 ∈ Icc (dyadicTime m (W.c i).j.val)
      (dyadicTime m ((W.c i).j.val+1)) := ((W.c i).layer hx).2
  change (W.c i).place x = (p,s) at he
  rw [he] at h
  have hlo := (dyadicTime_strict m).lt_iff_lt.mp (hs.1.trans_le h.2)
  have hhi := (dyadicTime_strict m).lt_iff_lt.mp (h.1.trans_lt hs.2)
  change (p,s) ∈ ⋃ i, W.active a b i
  refine mem_iUnion.mpr ⟨i,?_⟩
  rw [active,if_pos ⟨Nat.le_of_lt_succ hlo,hhi⟩]
  exact ⟨x,hx,he⟩

end Cutting

def input (P : FixedFlowHeight Ω) (m : ℕ) (U : ℕ → E d → ℝ) (x : E d) : ℝ :=
  if h : ∃ z : E d × ℕ, z.1 ∈ frontier (P.proxy : Set (E d)) ∧ z.2 ≤ 2^m ∧
    P.normalizedFlow P.height (z.1,dyadicTime m z.2) = x then U h.choose.2 h.choose.1 else 0

theorem input_eval (P : FixedFlowHeight Ω) (m : ℕ) (U : ℕ → E d → ℝ) (p : E d)
    (hp : p ∈ frontier (P.proxy : Set (E d))) (j : ℕ) (hj : j ≤ 2^m) :
    input P m U (P.normalizedFlow P.height (p,dyadicTime m j)) = U j p := by
  have h : ∃ z : E d × ℕ, z.1 ∈ frontier (P.proxy : Set (E d)) ∧ z.2 ≤ 2^m ∧
      P.normalizedFlow P.height (z.1,dyadicTime m z.2) =
      P.normalizedFlow P.height (p,dyadicTime m j) := ⟨(p,j),hp,hj,rfl⟩
  have hmem (q) (hq : q ∈ frontier (P.proxy : Set (E d))) (k) (hk : k ≤ 2^m) :
      (q,dyadicTime m k) ∈ P.normalizedCylinder :=
    ⟨hq,mul_nonneg (Nat.cast_nonneg k) (heightScale_pos m).le,
      ((dyadicTime_strict m).monotone hk).trans_eq (dyadicTime_end m)⟩
  have he := P.actual_short.normalized_injective
    (hmem _ h.choose_spec.1 _ h.choose_spec.2.1) (hmem p hp j hj) h.choose_spec.2.2
  have hp' : h.choose.1 = p := congrArg Prod.fst he
  have hj' : h.choose.2 = j := (dyadicTime_strict m).injective
    (show dyadicTime m h.choose.2 = dyadicTime m j from congrArg Prod.snd he)
  rw [input,dif_pos h,hj',hp']

namespace Cutting
variable (W : Cutting P Q m) (U : ℕ → E d → ℝ)

def time (p : E d) (t : ℝ) :=
  CompatibleNodal.interpolant W.R.mesh (input P m U) (P.normalizedFlow P.height (p,t))

theorem piece (i : Fin W.n) :
    let c := W.c i
    ∃ l : E d →ᵃ[ℝ] ℝ, ColumnNodes c.p (U c.j.val) (U (c.j.val+1)) l ∧
      ∀ x ∈ Δ, W.time U (columnFoot c.p x) (c.place x).2 = l x := by
  let c := W.c i
  obtain ⟨w,hw⟩ := W.cell i
  let b := orderedReferenceBasis W.R.mesh W.O w
  let T := W.R.mesh.T w
  let g := input P m U
  let r := CompatibleNodal.referencePiece W.R.mesh g w
  let l := r.comp (nodal β₀ b)
  have inv : (nodal β₀ b).comp (nodal b β₀) = AffineMap.id ℝ (E d) := by
    apply AffineMap.ext_on b.tot
    rintro _ ⟨k,rfl⟩
    rw [AffineMap.comp_apply,nodal_vertex,nodal_vertex]
    <;> rfl
  have hval (x) (hx : x ∈ Δ) : W.time U (columnFoot c.p x) (c.place x).2 = l x := by
    rw [← Cut.map_basis b] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    change CompatibleNodal.interpolant W.R.mesh g (c.chart (nodal b β₀ y)) =
      r (((nodal β₀ b).comp (nodal b β₀)) y)
    have hf : T.forward y = c.chart (nodal b β₀ y) := hw hy
    rw [inv,← hf]
    have hy' : y ∈ (W.R.mesh.T w).refCell := by
      rw [← orderedReferenceBasis_hull W.R.mesh W.O w]
      exact hy
    exact on_raw W.R g w y hy'
  have hv (k) : l (β₀ k) = g (c.chart (β₀ k)) := by
    have hx : b k ∈ affineBasisHull b := subset_convexHull ℝ _ (mem_range_self k)
    have he : T.forward (b k) = c.chart (nodal b β₀ (b k)) := hw hx
    rw [nodal_vertex] at he
    change r (nodal β₀ b (β₀ k)) = g (c.chart (β₀ k))
    rw [nodal_vertex,← he]
    change CompatibleNodal.referencePiece W.R.mesh g w
      (orderedReferenceBasis W.R.mesh W.O w k) =
      g ((W.R.mesh.T w).forward (orderedReferenceBasis W.R.mesh W.O w k))
    rw [orderedReferenceBasis_apply]
    exact CompatibleNodal.referencePiece_vertex W.R.mesh g w (W.O.permutation w k)
  refine ⟨l,?_,hval⟩
  intro k
  have hp := columnFoot_mem c.p (show β₀ k ∈ Δ from subset_convexHull ℝ _ (mem_range_self k))
  have ht := c.time k
  split at ht
  · left
    refine ⟨ht,?_⟩
    rw [hv]
    change input P m U (P.normalizedFlow P.height (columnFoot c.p (β₀ k),
      dyadicTime m c.j.val + (c.p.param (β₀ k)).2 * heightScale m)) = _
    rw [ht,zero_mul,add_zero]
    exact input_eval P m U _ hp _ c.j.isLt.le
  · right
    refine ⟨ht,?_⟩
    rw [hv]
    change input P m U (P.normalizedFlow P.height (columnFoot c.p (β₀ k),
      dyadicTime m c.j.val + (c.p.param (β₀ k)).2 * heightScale m)) = _
    rw [ht,one_mul,← dyadicTime_step]
    exact input_eval P m U _ hp _ c.j.isLt

end Cutting
end RitzPk.Completion.Public.Annular
