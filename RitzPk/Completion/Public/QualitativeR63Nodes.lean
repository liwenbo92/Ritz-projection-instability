import RitzPk.Completion.Public.StaircaseLabels
import RitzPk.Completion.Public.PolynomialPhysicalMesh

/-!
# Higher-order geometry nodes in a Lipschitz flow collar

Group the barycentric masses by the projected vertex. In particular the
two copies of the pivot are both counted. The base indexing below is in
the actual proxy cell, including zero entries off its boundary facet.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open RitzPk.Completion.Geometry PolynomialHistory.NodalImage
open scoped Classical BigOperators

variable {d m q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

theorem group_node (hq : 0 < q) (b c : AffineBasis (Fin (d+1)) ℝ (E d))
    (A : E d →ᵃ[ℝ] E d) (σ : Fin (d+1) → Fin (d+1))
    (h : ∀ i, A (b i) = c (σ i)) (a : BaryIndex d q) :
    ∃ w : BaryIndex d q, A (latticeNode b a) = latticeNode c w ∧
      ∀ j, mass w j = ∑ i with σ i = j, mass a i := by
  let n (j : Fin (d+1)) := ∑ i with σ i = j, mass a i
  have hn : ∑ j, n j = q :=
    (Finset.sum_fiberwise Finset.univ σ (mass a)).trans (mass_sum a)
  have hle (j) : n j ≤ q :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (n i)) (Finset.mem_univ j)).trans_eq hn
  let w : BaryIndex d q := ⟨fun j => ⟨n j,Nat.lt_succ_of_le (hle j)⟩,hn⟩
  refine ⟨w,?_,fun _ => rfl⟩
  unfold latticeNode
  rw [← Finset.univ.affineCombination_eq_linear_combination b _ (mass_real_sum a hq),
    Finset.univ.map_affineCombination _ _ (mass_real_sum a hq) A,
    Finset.univ.affineCombination_eq_linear_combination _ _ (mass_real_sum a hq)]
  rw [← Finset.sum_fiberwise Finset.univ σ]
  apply Finset.sum_congr rfl
  intro j _
  change _ = ((↑(∑ i with σ i = j, mass a i) : ℝ)/(q:ℝ)) • c j
  rw [Nat.cast_sum,Finset.sum_div,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.comp_apply,h,(Finset.mem_filter.mp hi).2]

def interp (b : AffineBasis (Fin (d+1)) ℝ (E d)) (q : ℕ) (f : E d → E d) (x : E d) : E d :=
  WithLp.toLp 2 (fun l => (latticeLift b (fun a : BaryIndex d q =>
    f (latticeNode b a) l)).val x)

theorem interp_node (b : AffineBasis (Fin (d+1)) ℝ (E d)) (f : E d → E d)
    (hq : 0 < q) (a : BaryIndex d q) : interp b q f (latticeNode b a) = f (latticeNode b a) := by
  ext l
  exact congrFun (latticeEval_lift b hq (fun i => f (latticeNode b i) l)) a

theorem interp_congr (b : AffineBasis (Fin (d+1)) ℝ (E d)) (f g : E d → E d)
    (h : ∀ a : BaryIndex d q, f (latticeNode b a) = g (latticeNode b a)) :
    interp b q f = interp b q g := by
  unfold interp
  simp_rw [h]

/-- The same interpolant is used by the moving polynomial mesh. -/
theorem interp_mesh (M : MappedMesh Ω) (i : Fin M.n) (hq : 0 < q) :
    interp (CompatibleNodal.referenceBasis M i) q (M.T i).forward = poly M q i := by
  funext x
  ext l
  rw [poly_apply]
  rfl

variable (F : FixedFlowHeight.SurfaceFacet (P := P) Q m) (p : F.Idx)
  (b : AffineBasis (Fin (d+1)) ℝ (E d)) (j : Fin (2^m))

def projection : E d →ᵃ[ℝ] E d :=
  (LinearMap.fst ℝ (E d) ℝ).toAffineMap.comp (F.param p b)

include j in
theorem projected_node (hq : 0 < q) (a : BaryIndex d q) :
    ∃ w : BaryIndex d q, (F.param p b (latticeNode b a)).1 =
      latticeNode (CompatibleNodal.referenceBasis (Q.mesh m) F.i) w ∧
      ∀ i, i ∉ F.s → mass w i = 0 := by
  let σ (i : Fin (d+1)) :=
    FixedChart.physicalVertexPermutation (Q.mesh m) F.i (F.foot p i).val
  have h (i : Fin (d+1)) : projection F p b (b i) =
      CompatibleNodal.referenceBasis (Q.mesh m) F.i (σ i) := by
    change (F.param p b (b i)).1 = _
    rw [(F.endpoints p b j i).1,FixedFlowHeight.SurfaceFacet.base,
      FixedChart.orderedReferenceBasis_apply]
    rfl
  obtain ⟨w,hw,hc⟩ := group_node hq b _ _ σ h a
  refine ⟨w,hw,?_⟩
  intro i hi
  rw [hc]
  apply Finset.sum_eq_zero
  intro t ht
  exact (hi ((Finset.mem_filter.mp ht).2 ▸
    (show σ t ∈ F.s from (F.foot p t).property))).elim

/-- Restrict the degree-q interpolant of the physical height on the
proxy mesh to this staircase. -/
def heightPiece (q : ℕ) (x : E d) : ℝ :=
  (FullMappedNodal.referencePiece (Q.mesh m) q P.height F.i).val (projection F p b x)

theorem height_degree (q : ℕ) : heightPiece F p b q ∈ totalDegreeSpace d q :=
  totalDegree_comp_affine (FullMappedNodal.referencePiece (Q.mesh m) q P.height F.i).property
    (projection F p b)

def exactChart (x : E d) := F.chart P.height j (F.param p b x)

def middle (q : ℕ) (x : E d) : E d :=
  let y := F.place j (F.param p b x)
  P.flow (y.1,y.2 * heightPiece F p b q x)

theorem middle_node (hq : 0 < q) (a : BaryIndex d q) :
    middle F p b j q (latticeNode b a) = exactChart F p b j (latticeNode b a) := by
  obtain ⟨w,hw,_⟩ := projected_node F p b j hq a
  have hh : heightPiece F p b q (latticeNode b a) =
      P.height ((F.place j (F.param p b (latticeNode b a))).1) := by
    change (FullMappedNodal.referencePiece (Q.mesh m) q P.height F.i).val
      (F.param p b (latticeNode b a)).1 = P.height
        (((Q.mesh m).T F.i).forward (F.param p b (latticeNode b a)).1)
    rw [hw]
    exact FullMappedNodal.referencePiece_node _ q hq _ _ w
  unfold middle
  rw [hh]
  rfl

theorem nodal_identity (hq : 0 < q) :
    interp b q (exactChart F p b j) = interp b q (middle F p b j q) :=
  interp_congr b _ _ (fun a => (middle_node F p b j hq a).symm)

theorem outer_node (hq : 0 < q) (a : BaryIndex d q)
    (ha : (F.place j (F.param p b (latticeNode b a))).2 = 1) :
    interp b q (middle F p b j q) (latticeNode b a) ∈ frontier (Ω : Set (E d)) := by
  rw [interp_node b _ hq,middle_node F p b j hq,P.boundary_eq]
  have hp := F.param_mem p b (latticeNode_mem b hq a)
  refine ⟨_,(F.layer j hp).1,?_⟩
  unfold exactChart FixedFlowHeight.SurfaceFacet.chart FixedFlowHeight.normalizedFlow
  rw [ha,one_mul]

end RitzPk.Completion.Public.QualitativeFlow
