import RitzPk.Completion.Public.LipschitzR65Projection
import RitzPk.Completion.Public.QualitativeR64Assembly
import RitzPk.Completion.Geometry.HeightBestSelection

/-!
# Finite cuts on the actual original ordered grid

Use every fine cell whose original parent is outside the core class.
The union of their closed physical cells contains the entire true collar,
including its lower seam by a one-sided limit. Use the same cells and the
same inherited basis order when identifying their normalized coordinates.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.AffineInterpolation
open RitzPk.Completion.Geometry PersistentReference FixedFlowHeight QualitativeFlow
open scoped Classical Topology

variable {n : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy} {D : ℝ}

structure OrderedBase (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (D : ℝ) where
  R : FixedRealization Ω
  O : Order R.mesh
  classify : ∀ i, Core P D (R.mesh.T i) ∨
    InitialStair P Q 0 (orderedReferenceBasis R.mesh O i) (R.mesh.T i).forward

set_option maxHeartbeats 1800000 in
theorem ordered_base (hd : 2 ≤ n+1) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) {D : ℝ}
    (hc : ∀ i, Core P D ((Q.mesh 0).T i))
    (hzero : Q.mesh 0 = Q.initial.mesh)
    (hpos : ∀ m, 0 < m → Q.mesh m = FixedGrid.dyadicMesh Q.initial.toFixedRealization m) :
    Nonempty (OrderedBase P Q D) := by
  let b := FixedGrid.canonicalBasis (n+1)
  let X := original P Q hd 0 b
  obtain ⟨O,hr⟩ := refine_rank X.R.mesh (columnRank P Q)
  refine ⟨⟨X.R,O,?_⟩⟩
  intro i
  by_cases hi : i ∈ range X.old
  · obtain ⟨t,rfl⟩ := hi
    left
    rw [X.old_T]
    exact hc t
  right
  obtain ⟨F,j,p,hv,he⟩ := X.collar i hi
  refine ordered_stair F j p b X.R.mesh O i (hr i) hv he ?_
  intro e
  refine ⟨_,?_,SurfaceTrace.of_dyadic hzero hpos F e⟩
  intro a
  rw [AffineMap.comp_apply,orderedFaceAffine_chainVertex,macroReferenceMap_chainVertex]
  <;> rfl

namespace OrderedBase
variable (X : OrderedBase P Q D)

def raw (m : ℕ) := Grid.rawFixedSubdivision X.R X.O (2^m) (by positivity)

def order (m : ℕ) : Order (X.raw m).mesh :=
  Grid.inheritedOrder X.R X.O (2^m) (by positivity)

abbrev Outside (m : ℕ) := {w : Fin (X.raw m).mesh.n //
  ¬ Core P D (X.R.mesh.T ((X.raw m).parent w))}

/-- The same generating label that defines the inherited order gives
the positive gap in the chain, even if the level jump is large. -/
theorem chain (m : ℕ) (hm : 0 < m) (w : Fin (X.raw m).mesh.n) :
    Chain (orderedReferenceBasis X.R.mesh X.O ((X.raw m).parent w)) m
      (orderedReferenceBasis (X.raw m).mesh (X.order m) w) := by
  have hN : 0 < 2^m := by positivity
  let s := (Grid.enumeration X.R.mesh X.O (2^m) hN).symm w
  let z := Grid.chainLabel X.R.mesh X.O (2^m) hN s
  have he : orderedReferenceBasis (X.raw m).mesh (X.order m) w =
      Grid.bases X.R.mesh X.O s.1 (2^m) hN z := by
    change orderedReferenceBasis (Grid.rawMesh X.R X.O (2^m) hN)
      (Grid.inheritedOrder X.R X.O (2^m) hN) w = _
    simpa only [s,z,Equiv.apply_symm_apply] using
      Grid.inherited_orderedReferenceBasis X.R X.O (2^m) hN s
  rw [he]
  let b := orderedReferenceBasis X.R.mesh X.O s.1
  have h : Chain b 0 b := Chain.root
  have hk := h.step m hm z
  rw [Nat.zero_add] at hk
  exact hk

private theorem represented (m : ℕ) (hm : 0 < m) (w : X.Outside m) :
    ∃ c : Cut P Q m, c.Represents
      (orderedReferenceBasis (X.raw m).mesh (X.order m) w.val)
      ((X.raw m).mesh.T w.val).forward := by
  rw [(X.raw m).forward_eq]
  exact cut_chain ((X.classify _).resolve_left w.property) (X.chain m hm w.val)

private def chosenCut (m : ℕ) (hm : 0 < m) (w : X.Outside m) : Cut P Q m :=
  (X.represented m hm w).choose

private theorem covered_positive (m : ℕ) {z : E (n+1) × ℝ}
    (hz : z ∈ P.normalizedCylinder) (ht : 0 < z.2) :
    P.normalizedFlow P.height z ∈ ⋃ w : X.Outside m, ((X.raw m).mesh.T w.val).cell := by
  let y := P.normalizedFlow P.height z
  have hstrip : y ∈ P.closedStrip P.height := by
    rw [← P.actual_short.normalized_image]
    exact ⟨z,hz,rfl⟩
  have hy : y ∈ closure (Ω : Set (E (n+1))) := by
    rw [show (Ω : Set (E (n+1))) = P.subgraph P.height from P.domain_eq,
      P.actual_short.closure_eq]
    exact Or.inr hstrip
  rw [(X.raw m).mesh.cover] at hy
  obtain ⟨w,hw⟩ := mem_iUnion.mp hy
  have hn : ¬ Core P D (X.R.mesh.T ((X.raw m).parent w)) := by
    intro hc
    have hp : y ∈ frontier (P.proxy : Set (E (n+1))) :=
      P.actual_short.normalized_seam.subset ⟨hstrip,hc.inside ((X.raw m).physical_subset w hw)⟩
    have he : z = (y,0) := P.actual_short.normalized_injective hz
      ⟨hp,le_rfl,zero_le_one⟩ (P.normalized_zero P.height y hp).symm
    exact ht.ne (congrArg Prod.snd he).symm
  exact mem_iUnion.mpr ⟨⟨w,hn⟩,hw⟩

private theorem covered (m : ℕ) {z : E (n+1) × ℝ} (hz : z ∈ P.normalizedCylinder) :
    P.normalizedFlow P.height z ∈ ⋃ w : X.Outside m, ((X.raw m).mesh.T w.val).cell := by
  have ht₀ : 0 ≤ z.2 := hz.2.1
  rcases ht₀.eq_or_lt with h | h
  · let z' (k : ℕ) := (z.1,heightScale k)
    have hs (k) : z' k ∈ P.normalizedCylinder :=
      ⟨hz.1,(heightScale_pos k).le,pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)⟩
    have ht : Tendsto (fun k => P.normalizedFlow P.height (z' k)) atTop
        (𝓝 (P.normalizedFlow P.height z)) := by
      have ht' : Tendsto (fun k => P.normalizedConstant P.heightLip * heightScale k)
          atTop (𝓝 0) := by
        simpa only [mul_zero] using heightScale_tendsto_zero.const_mul
          (P.normalizedConstant P.heightLip)
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ ht')
      intro k
      apply (P.actual_short.normalized_metric (z' k) (hs k) z hz).2.trans_eq
      have hd : dist (z' k) z = heightScale k := by
        rw [Prod.dist_eq]
        change max (dist z.1 z.1) (dist (heightScale k) z.2) = _
        rw [← h,dist_self,Real.dist_eq,sub_zero,abs_of_pos (heightScale_pos k),
          max_eq_right (heightScale_pos k).le]
      rw [hd]
    have hc : IsClosed (⋃ w : X.Outside m, ((X.raw m).mesh.T w.val).cell) :=
      isClosed_iUnion_of_finite (fun w => ((X.raw m).mesh.T w.val).compactCell.isClosed)
    exact hc.mem_of_tendsto ht (Eventually.of_forall fun k =>
      X.covered_positive m (hs k) (heightScale_pos k))
  · exact X.covered_positive m hz h

private theorem cover_cut (m : ℕ) (hm : 0 < m) :
    P.normalizedCylinder ⊆ ⋃ w : X.Outside m, (X.chosenCut m hm w).carrier := by
  intro z hz
  obtain ⟨w,hw⟩ := mem_iUnion.mp (X.covered m hz)
  let T := (X.raw m).mesh.T w.val
  let b := orderedReferenceBasis (X.raw m).mesh (X.order m) w.val
  let x := T.inverse (P.normalizedFlow P.height z)
  let y := nodal b (FixedGrid.canonicalBasis (n+1)) x
  let c := X.chosenCut m hm w
  have hx : x ∈ affineBasisHull b := by
    rw [show affineBasisHull b = T.refCell from orderedReferenceBasis_hull _ _ _]
    exact T.mapsInverse hw
  have hy : y ∈ affineBasisHull (FixedGrid.canonicalBasis (n+1)) := Cut.mapped b hx
  have he : T.forward x = c.chart y := (X.represented m hm w).choose_spec hx
  refine mem_iUnion.mpr ⟨w,y,hy,?_⟩
  exact P.actual_short.normalized_injective (c.inside hy) hz
    (he.symm.trans (T.rightInverse hw))

def cutting (m : ℕ) (hm : 0 < m) : Cutting P Q m where
  R := (X.raw m).realization
  O := X.order m
  n := Fintype.card (X.Outside m)
  c i := X.chosenCut m hm ((Fintype.equivFin (X.Outside m)).symm i)
  cell i := ⟨((Fintype.equivFin (X.Outside m)).symm i).val,
    (X.represented m hm ((Fintype.equivFin (X.Outside m)).symm i)).choose_spec⟩
  cover := by
    intro z hz
    obtain ⟨w,hw⟩ := mem_iUnion.mp (X.cover_cut m hm hz)
    refine mem_iUnion.mpr ⟨Fintype.equivFin (X.Outside m) w,?_⟩
    change z ∈ (X.chosenCut m hm ((Fintype.equivFin (X.Outside m)).symm
      (Fintype.equivFin (X.Outside m) w))).carrier
    rwa [Equiv.symm_apply_apply]

theorem classify_grid (m : ℕ) (hm : 0 < m) (w : Fin (X.raw m).mesh.n) :
    Core P D (X.R.mesh.T ((X.raw m).parent w)) ∨
      ∃ i : Fin (X.cutting m hm).n, ((X.cutting m hm).c i).Represents
        (orderedReferenceBasis (X.cutting m hm).R.mesh (X.cutting m hm).O w)
        ((X.cutting m hm).R.mesh.T w).forward := by
  by_cases h : Core P D (X.R.mesh.T ((X.raw m).parent w))
  · exact Or.inl h
  let t : X.Outside m := ⟨w,h⟩
  right
  refine ⟨Fintype.equivFin (X.Outside m) t,?_⟩
  change (X.chosenCut m hm ((Fintype.equivFin (X.Outside m)).symm
    (Fintype.equivFin (X.Outside m) t))).Represents _ _
  rw [Equiv.symm_apply_apply]
  exact (X.represented m hm t).choose_spec

end OrderedBase
end RitzPk.Completion.Public.Annular
