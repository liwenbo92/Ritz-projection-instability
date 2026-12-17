import RitzPk.Completion.Public.QualitativeR63Height
import RitzPk.Completion.Public.QualitativeR63Wide
import RitzPk.Completion.Public.StaircaseFitting
import RitzPk.Completion.Core.CompleteNodalAssembly

/-!
# A single scalar height on the full proxy frontier

Keep all q-lattice values, including the pivot multiplicities. The
Lipschitz constant comes from the facet estimate and uniform scalar
selection. It does not depend on the number of visible faces.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric
open RitzPk.Completion.Geometry FullMappedNodal FixedFlowHeight
open scoped NNReal Classical Topology

variable {d m q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

/-- Only the trace is used. On the complement of the closed carrier,
the total function inherits the default of full mapped nodal assembly. -/
def globalHeight (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (m q : ℕ) :=
  FullMappedNodal.interpolant (Q.mesh m) q P.height

/-- The two compatibility clauses of the fixed refinement suffice,
so no new volume realization or inverse chart estimates are needed. -/
private theorem in_cell (hq : 0 < q) (i : Fin (Q.mesh m).n)
    {x : E d} (hx : x ∈ ((Q.mesh m).T i).refCell) :
    globalHeight P Q m q (((Q.mesh m).T i).forward x) =
      (referencePiece (Q.mesh m) q P.height i).val x := by
  let M := Q.mesh m
  let y := (M.T i).forward x
  have hy : y ∈ (M.T i).cell := (M.T i).mapsForward hx
  have agree (j : Fin M.n) (hj : y ∈ (M.T j).cell) :
      piece M q P.height j y = (referencePiece M q P.height i).val x := by
    by_cases h : i = j
    · subst j
      unfold piece y
      rw [Function.comp_apply,(M.T i).leftInverse hx]
    obtain ⟨s,t,hs,ht⟩ := (Q.unchanged m).faceToFace i j h
    obtain ⟨A,hA,he⟩ := (Q.unchanged m).compatible i j h s t hs.symm ht.symm
    have hm : y ∈ M.physicalFace i s := by rw [← hs]; exact ⟨hy,hj⟩
    obtain ⟨z,hz,hzy⟩ := hm
    have hzx : z = x := FixedChart.forward_injOn M i
      (FixedChart.referenceFace_subset M i s hz) hx hzy
    subst z
    have hj' : (M.T j).inverse y = A x := by
      have hmap : (M.T j).forward (A x) = y := he hz
      rw [← hmap,(M.T j).leftInverse (FixedChart.referenceFace_subset _ _ _ (hA.mapsTo hz))]
    have hface := latticeLift_eqOn_affine_face (CompatibleNodal.referenceBasis M i)
      (CompatibleNodal.referenceBasis M j) hq s t A hA
      (P.height ∘ (M.T i).forward) (P.height ∘ (M.T j).forward)
      (fun _ hw => congrArg P.height (he hw).symm)
    unfold piece
    rw [Function.comp_apply,hj']
    exact (hface hz).symm
  change FullMappedNodal.interpolant M q P.height y = _
  have hit : ∃ j, y ∈ (M.T j).cell := ⟨i,hy⟩
  rw [FullMappedNodal.interpolant,dif_pos hit]
  exact agree _ hit.choose_spec

theorem projected_globalHeight (hq : 0 < q) (F : SurfaceFacet (P := P) Q m)
    {b : AffineBasis (Fin (d+1)) ℝ (E d)} (p : ProjectedMap F b) (j : Fin (2^m))
    {x : E d} (hx : x ∈ affineBasisHull b) :
    globalHeight P Q m q (F.place j (p.param x)).1 = p.height q x :=
  in_cell (P := P) (Q := Q) hq F.i (FixedChart.referenceFace_subset _ _ _ (p.maps hx).1)

theorem globalHeight_piece (hq : 0 < q) (F : SurfaceFacet (P := P) Q m)
    (p : F.Idx) (b : AffineBasis (Fin (d+1)) ℝ (E d)) (j : Fin (2^m))
    {x : E d} (hx : x ∈ affineBasisHull b) :
    globalHeight P Q m q (F.place j (F.param p b x)).1 = heightPiece F p b q x :=
  in_cell (P := P) (Q := Q) hq F.i (FixedChart.referenceFace_subset _ _ _ (F.param_mem p b hx).1)

private theorem boundary (P : FixedFlowHeight Ω) :
    HasOneSidedLipschitzBoundary (P.proxy : Set (E d)) := by
  have h₂ : HasOneSidedC2Boundary (P.proxy : Set (E d)) := by
    intro x hx
    obtain ⟨G,hg⟩ := P.proxySmooth 2 x hx
    exact ⟨G,by simpa using hg⟩
  intro x hx
  obtain ⟨G,K,hk⟩ := h₂.exists_lipschitz_boundaryGraph hx
  exact ⟨G,K,hk.lipschitzOnWith⟩

private theorem visible (Q : SurfaceP1Hierarchy P.proxy) (hd : 2 ≤ d) (m : ℕ)
    (x : E d) (hx : x ∈ frontier (P.proxy : Set (E d))) :
    ∃ F : SurfaceFacet (P := P) Q m, x ∈ (Q.mesh m).physicalFace F.i F.s := by
  obtain ⟨i,s,hs,hside,hx'⟩ := SurfaceChart.actual_boundary_facet hd (boundary P)
    (Q.mesh m) (Q.boundary m) (SurfaceParent.forward_lipschitz (Q.unchanged m)) x hx
  exact ⟨⟨i,s,hs,hside⟩,hx'⟩

theorem globalHeight_bounds (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 2 ≤ d) (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℝ≥0, ∀ᶠ m : ℕ in atTop,
      LipschitzOnWith L (globalHeight P Q m q) (frontier (P.proxy : Set (E d))) ∧
      ∀ x ∈ frontier (P.proxy : Set (E d)),
        dist (globalHeight P Q m q x) (P.height x) ≤ C * heightScale m ∧
        P.lower/2 < globalHeight P Q m q x ∧ globalHeight P Q m q x < (wider P).upper := by
  have hd' : 0 < d := by omega
  obtain ⟨C,hC,hheight⟩ := height_bounds P Q hd' hq
  obtain ⟨K,hK,hfacet⟩ := facet_lipschitz P Q hd' hq
  let K₀ : ℝ≥0 := ⟨K,hK.le⟩
  have hu := (wider P).lower_pos.le.trans (wider P).lower_upper
  obtain ⟨L,hL⟩ := SurfaceChart.uniform_selection (boundary P)
    (P.proxyBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure)
    K₀ ⟨_,hu⟩
  refine ⟨C,hC,L,?_⟩
  filter_upwards [hheight] with m hm
  let g := globalHeight P Q m q
  let S (F : SurfaceFacet (P := P) Q m) := (Q.mesh m).physicalFace F.i F.s
  have point (x : E d) (hx : x ∈ frontier (P.proxy : Set (E d))) :
      dist (g x) (P.height x) ≤ C * heightScale m ∧
      P.lower/2 < g x ∧ g x < (wider P).upper := by
    obtain ⟨F,z,hz,rfl⟩ := visible (P := P) Q hd m x hx
    have hw : (z,0) ∈ F.product := ⟨hz,le_rfl,zero_le_one⟩
    rw [← F.cover] at hw
    obtain ⟨p,hp⟩ := mem_iUnion.mp hw
    let b := FixedGrid.canonicalBasis d
    rw [← F.param_image p b] at hp
    obtain ⟨t,ht,he⟩ := hp
    let j : Fin (2^m) := ⟨0,by positivity⟩
    have h := hm F p j t ht
    have hg := globalHeight_piece hq F p b j ht
    change dist (g (F.place j (z,0)).1) (P.height (F.place j (z,0)).1) ≤ _ ∧
      P.lower/2 < g (F.place j (z,0)).1 ∧ g (F.place j (z,0)).1 < _
    unfold g
    rw [← he,hg]
    exact ⟨h.2.2.1,h.1,h.2.1⟩
  refine ⟨?_,point⟩
  have hclosed (F : SurfaceFacet (P := P) Q m) : IsClosed (S F) := by
    have hc : IsCompact ((Q.mesh m).referenceFace F.i F.s) := by
      rw [← F.base_hull]
      exact (finite_range F.base).isCompact_convexHull ℝ
    exact (hc.image_of_continuousOn (((Q.mesh m).T F.i).forwardCont.mono
      (FixedChart.referenceFace_subset _ _ _))).isClosed
  have pieceLip (F : SurfaceFacet (P := P) Q m) : LipschitzOnWith K₀ g (S F) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    unfold g
    rw [in_cell (P := P) (Q := Q) hq F.i (FixedChart.referenceFace_subset _ _ _ hx),
        in_cell (P := P) (Q := Q) hq F.i (FixedChart.referenceFace_subset _ _ _ hy)]
    exact hfacet m F x hx y hy
  have hcont : ContinuousOn g (frontier (P.proxy : Set (E d))) := by
    apply ((locallyFinite_of_finite S).continuousOn_iUnion hclosed
      (fun F => (pieceLip F).continuousOn)).mono
    exact fun x hx => mem_iUnion.mpr (visible (P := P) Q hd m x hx)
  choose a ha he using fun F => (pieceLip F).extend_real
  letI : Fintype (SurfaceFacet (P := P) Q m) := Fintype.ofFinite _
  let e := Fintype.equivFin (SurfaceFacet (P := P) Q m)
  refine hL _ g (fun i => a (e.symm i)) hcont ?_ (fun i => ha _) ?_
  · intro x hx
    have h := (point x hx).2
    rw [Real.norm_eq_abs,abs_of_pos ((half_pos P.lower_pos).trans h.1)]
    exact h.2.le
  · intro x hx
    obtain ⟨F,hF⟩ := visible (P := P) Q hd m x hx
    exact ⟨e F,by rw [e.symm_apply_apply]; exact he F hF⟩

end RitzPk.Completion.Public.QualitativeFlow
