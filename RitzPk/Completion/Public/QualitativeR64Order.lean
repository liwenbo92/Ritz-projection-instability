import RitzPk.Completion.Public.QualitativeR64Projection
import RitzPk.Completion.Public.FlowHeightC2

/-!
# One global order on the true mesh

At level zero sort by proxy vertex, breaking the tie in a column by
putting its upper copy first. Refine the resulting preorder on the whole
mesh by the genuine finite vertex rank. A single order then serves every
collar simplex, the smooth volume and their intersections.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry FixedFlowHeight PersistentReference
open scoped Classical

section Rank
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

/-- Strict comparisons are protected under the finite tie break. -/
theorem refine_rank (M : MappedMesh Ω) (r : E d → ℕ) :
    ∃ O : Order M, ∀ i a b, r (FixedChart.physicalVertex M i a) <
      r (FixedChart.physicalVertex M i b) → O.rank (FixedChart.physicalVertex M i a) <
        O.rank (FixedChart.physicalVertex M i b) := by
  let U := finiteVertexUnion (FixedChart.physicalVertex M)
  let h (x : E d) := r x * U.card + vertexRank U x
  have lt (x) (hx : x ∈ U) (y) (hl : r x < r y) : h x < h y := by
    calc
      _ < r x * U.card + U.card := Nat.add_lt_add_left (vertexRank_lt_card U hx) _
      _ = (r x + 1)*U.card := (Nat.succ_mul _ _).symm
      _ ≤ r y * U.card := Nat.mul_le_mul_right _ hl
      _ ≤ _ := Nat.le_add_right _ _
  have hj (i : Fin M.n) : Function.Injective
      ((fun x => (h x : ℝ)) ∘ FixedChart.physicalVertex M i) := by
    intro a b hab
    let x := FixedChart.physicalVertex M i a
    let y := FixedChart.physicalVertex M i b
    have hx : x ∈ U := mem_finiteVertexUnion _ _ _
    have hy : y ∈ U := mem_finiteVertexUnion _ _ _
    have he : h x = h y := by
      change (h x : ℝ) = (h y : ℝ) at hab
      exact_mod_cast hab
    have hr : r x = r y := le_antisymm (le_of_not_gt fun l => (lt _ hy _ l).ne he.symm)
      (le_of_not_gt fun l => (lt _ hx _ l).ne he)
    apply FixedChart.physicalVertex_injective M i
    apply vertexRank_injOn U hx hy
    unfold h at he
    rw [hr] at he
    exact Nat.add_left_cancel he
  refine ⟨Order.of_rank M _ hj,?_⟩
  intro i a b hab
  change (h (FixedChart.physicalVertex M i a) : ℝ) < (h (FixedChart.physicalVertex M i b) : ℝ)
  have hl := lt _ (show FixedChart.physicalVertex M i a ∈ U from mem_finiteVertexUnion _ i a) _ hab
  exact_mod_cast hl

def columnRank (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (x : E d) : ℕ :=
  if h : ∃ z ∈ P.normalizedCylinder, P.normalizedFlow P.height z = x then
    2 * FixedChart.physicalVertexRank (Q.mesh 0) h.choose.1 +
      (if h.choose.2 = 0 then 1 else 0)
  else 0

theorem columnRank_eval (Q : SurfaceP1Hierarchy P.proxy) {z : E d × ℝ}
    (hz : z ∈ P.normalizedCylinder) :
    columnRank P Q (P.normalizedFlow P.height z) =
      2 * FixedChart.physicalVertexRank (Q.mesh 0) z.1 + (if z.2 = 0 then 1 else 0) := by
  have h : ∃ w ∈ P.normalizedCylinder, P.normalizedFlow P.height w = P.normalizedFlow P.height z :=
    ⟨z,hz,rfl⟩
  rw [columnRank,dif_pos h,P.actual_short.normalized_injective h.choose_spec.1 hz h.choose_spec.2]

end Rank

section Root
variable {n : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {F : SurfaceFacet (P := P) Q 0}

local notation "V" => E (n+1)
local notation "B" => AffineBasis (Fin (n+2)) ℝ (E (n+1))

private def pick (F : SurfaceFacet (P := P) Q 0) (e : Fin (n+1) ↪o F.Idx)
    (r : Fin (n+1)) (k : Fin (n+2)) :=
  F.labels.symm (if k.val = r.val then none else some (e (r.predAbove k)))

private theorem pick_eq (e : Fin (n+1) ↪o F.Idx) (b : B)
    (r : Fin (n+1)) (k : Fin (n+2)) :
    F.param (e r) b (b (pick F e r k)) =
      (F.base (e (r.predAbove k)),if r.val < k.val then (0:ℝ) else 1) := by
  have hv := InitialStair.collapse_val r k
  rw [SurfaceFacet.param,nodal_vertex,Function.comp_apply,pick,Equiv.apply_symm_apply]
  by_cases h : k.val = r.val
  · have h₁ : ¬ r.val < k.val := by omega
    have he : r.predAbove k = r := Fin.ext (by rw [hv,if_neg h₁,h])
    rw [if_pos h,he,if_neg h₁] <;> rfl
  rw [if_neg h,Staircase.vertex]
  by_cases h' : r.val < k.val
  · have hn : ¬ e (r.predAbove k) < e r := by
      rw [e.lt_iff_lt]
      change ¬ (r.predAbove k).val < r.val
      rw [hv,if_pos h']
      omega
    rw [if_neg hn,if_pos h']
  · have hp : e (r.predAbove k) < e r := by
      rw [e.lt_iff_lt]
      change (r.predAbove k).val < r.val
      rw [hv,if_neg h']
      omega
    rw [if_pos hp,if_neg h']

private theorem pick_mono (F : SurfaceFacet (P := P) Q 0)
    (e : Fin (n+1) ↪o F.Idx) (r : Fin (n+1)) (j : Fin (2^0)) (b : B)
    (M : MappedMesh Ω) (i : Fin M.n)
    (hv : M.vertices i = b)
    (he : EqOn (M.T i).forward (F.chart P.height j ∘ F.param (e r) b) (affineBasisHull b)) :
    StrictMono (columnRank P Q ∘ FixedChart.physicalVertex M i ∘ pick F e r) := by
  let a (l : Fin (n+1)) := FixedChart.physicalVertexRank (Q.mesh 0)
      (((Q.mesh 0).T F.i).forward (F.base (e l)))
  have ha : StrictMono a := F.ranks.comp e.strictMono
  have code (k : Fin (n+2)) :
      columnRank P Q (FixedChart.physicalVertex M i (pick F e r k)) =
        2*a (r.predAbove k) + if r.val < k.val then 1 else 0 := by
    have hx : b (pick F e r k) ∈ affineBasisHull b :=
      subset_convexHull ℝ _ (mem_range_self _)
    have hz := P.normalized_layer_subset 0 j (F.layer j (F.param_mem (e r) b hx))
    have hj : j.val = 0 := by have h := j.isLt; norm_num at h <;> omega
    rw [FixedChart.physicalVertex,hv,he hx,Function.comp_apply,SurfaceFacet.chart,
      columnRank_eval Q hz,pick_eq e b r k]
    unfold a SurfaceFacet.place
    by_cases h : r.val < k.val <;> simp [h,dyadicTime,hj,heightScale]
  intro k l h
  simp only [Function.comp_apply,code]
  have hk := InitialStair.collapse_val r k
  have hl := InitialStair.collapse_val r l
  by_cases h₁ : r.predAbove k < r.predAbove l
  · have := ha h₁
    split_ifs <;> omega
  have h₂ : r.predAbove k = r.predAbove l := Fin.ext (by split_ifs at hk hl <;> omega)
  rw [h₂]
  have h₃ : ¬ r.val < k.val := by split_ifs at hk hl <;> omega
  have h₄ : r.val < l.val := by split_ifs at hk hl <;> omega
  rw [if_neg h₃,if_pos h₄]
  omega

/-- Characterize the sorted reference tuple using its strictly increasing
column codes. The proxy permutation occurs only at the initial level. -/
private theorem sorted_basis (F : SurfaceFacet (P := P) Q 0)
    (e : Fin (n+1) ↪o F.Idx) (r : Fin (n+1)) (j : Fin (2^0)) (b : B)
    (M : MappedMesh Ω) (O : Order M) (i : Fin M.n)
    (hr : ∀ a b, columnRank P Q (FixedChart.physicalVertex M i a) <
        columnRank P Q (FixedChart.physicalVertex M i b) →
      O.rank (FixedChart.physicalVertex M i a) < O.rank (FixedChart.physicalVertex M i b))
    (hv : M.vertices i = b)
    (he : EqOn (M.T i).forward (F.chart P.height j ∘ F.param (e r) b) (affineBasisHull b)) :
    ∀ k, orderedReferenceBasis M O i k = b (pick F e r k) := by
  let f := (O.permutation i).symm ∘ pick F e r
  have hf : StrictMono f := by
    intro k l h
    apply (O.strictMono i).lt_iff_lt.mp
    simp only [f,Function.comp_apply,Equiv.apply_symm_apply]
    exact hr _ _ (pick_mono F e r j b M i hv he h)
  intro k
  let g : Fin (n+2) ↪o Fin (n+2) := {
    toFun := f
    inj' := hf.injective
    map_rel_iff' := by intro a b; exact hf.le_iff_le }
  have h := congrArg (O.permutation i) (show f k = k from finOrderEmbedding_apply_eq g k)
  simp only [f,Function.comp_apply,Equiv.apply_symm_apply] at h
  rw [orderedReferenceBasis_apply,hv,← h]

private theorem erase (r : Fin (n+1)) (k : Fin (n+2)) :
    deleteCoordinate r (chainVertex (Equiv.refl _) k) =
      chainVertex (Equiv.refl _) (r.predAbove k) := by
  ext a
  simp only [chainVertex,deleteCoordinate,Equiv.refl_symm,Equiv.refl_apply,
    succAbove_val_lt_iff_lt_predAbove]
  split_ifs <;> rfl

set_option maxHeartbeats 1500000 in
/-- Once the proxy supplies its projected cells, sorting at the root
identifies the full-layer chart exactly on the closed reference hull. -/
theorem ordered_stair (F : SurfaceFacet (P := P) Q 0) (j : Fin (2^0)) (p : F.Idx)
    (b : B) (M : MappedMesh Ω) (O : Order M) (i : Fin M.n)
    (hr : ∀ a b, columnRank P Q (FixedChart.physicalVertex M i a) <
        columnRank P Q (FixedChart.physicalVertex M i b) →
      O.rank (FixedChart.physicalVertex M i a) < O.rank (FixedChart.physicalVertex M i b))
    (hv : M.vertices i = b)
    (he : EqOn (M.T i).forward (F.chart P.height j ∘ F.param p b) (affineBasisHull b))
    (ht : ∀ e : Fin (n+1) ↪o F.Idx, ∃ u : (Fin n → ℝ) →ᵃ[ℝ] V,
      (∀ k, u (chainVertex (Equiv.refl _) k) = F.base (e k)) ∧
      SurfaceTrace P Q u ((Q.mesh 0).T F.i).forward) :
    InitialStair P Q 0 (orderedReferenceBasis M O i) (M.T i).forward := by
  have hcard : (Finset.univ : Finset F.Idx).card = n+1 := by
    rw [Finset.card_univ,Fintype.card_congr F.perm,Fintype.card_coe,F.card]
  let e : Fin (n+1) ↪o F.Idx := Finset.univ.orderEmbOfFin hcard
  have hm : p ∈ range e := by
    rw [show range e = (Finset.univ : Finset F.Idx) from Finset.range_orderEmbOfFin _ hcard]
    exact Finset.mem_univ _
  obtain ⟨r,rfl⟩ := hm
  have hh := sorted_basis F e r j b M O i hr hv he
  obtain ⟨u,hu,htrace⟩ := ht e
  let b₀ := orderedReferenceBasis M O i
  let π := macroReferenceInverse b₀
  let A := F.param (e r) b
  have hbase : (LinearMap.fst ℝ V ℝ).toAffineMap.comp A =
      u.comp ((InitialStair.deletion r).toAffineMap.comp π) := by
    apply AffineMap.ext_on b₀.tot
    rintro _ ⟨k,rfl⟩
    change (A (b₀ k)).1 = u (deleteCoordinate r (macroReferenceInverse b₀ (b₀ k)))
    rw [macroReferenceInverse_vertex,erase,hu,show b₀ k = _ from hh k]
    exact congrArg Prod.fst (pick_eq e b r k)
  let y : V →ᵃ[ℝ] ℝ := (LinearMap.proj (R := ℝ) r).toAffineMap.comp π
  have htime : (LinearMap.snd ℝ V ℝ).toAffineMap.comp A =
      AffineMap.const ℝ V (1:ℝ) - y := by
    apply AffineMap.ext_on b₀.tot
    rintro _ ⟨k,rfl⟩
    change (F.param (e r) b (b₀ k)).2 = 1 - macroReferenceInverse b₀ (b₀ k) r
    rw [macroReferenceInverse_vertex,show b₀ k = _ from hh k,pick_eq e b r k]
    by_cases h : r.val < k.val <;> simp [chainVertex,h]
  refine ⟨b₀,u,_,r,Chain.root,htrace,?_⟩
  intro x hx
  have hb : x ∈ affineBasisHull b := by
    rw [← show affineBasisHull b₀ = affineBasisHull b by
      rw [orderedReferenceBasis_hull,M.refSimplex,hv] <;> rfl]
    exact hx
  have h₁ : (A x).1 = u (deleteCoordinate r (π x)) := DFunLike.congr_fun hbase x
  have h₂ : (A x).2 = 1 - π x r := DFunLike.congr_fun htime x
  have hj : j.val = 0 := by have h := j.isLt; norm_num at h <;> omega
  rw [he hb]
  change P.normalizedFlow P.height
    (((Q.mesh 0).T F.i).forward (A x).1,dyadicTime 0 j.val + (A x).2 * heightScale 0) = _
  rw [h₁,h₂,hj]
  simp only [dyadicTime,heightScale,pow_zero,Nat.cast_zero,zero_mul,mul_one,zero_add] <;> rfl

end Root
end RitzPk.Completion.Public.QualitativeFlow
