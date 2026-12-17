import RitzPk.Completion.Public.StaircaseTile

/-!
# Vertex matches determine agreement on an entire curved staircase face

The physical base maps may be nonlinear. On their common face the
old mesh supplies an affine change of reference coordinates. Compare
the two projected coordinates through this change, then compare the
global normalized times. Both comparisons extend from vertices.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet.Models
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.Prism
open scoped NNReal Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {m : ℕ} {u : E d → ℝ} {L : ℝ≥0}
  {F G : SurfaceFacet (P := P) Q m} {p : F.Idx} {q : G.Idx} {j l : Fin (2^m)}
  {b c : AffineBasis (Fin (d+1)) ℝ (E d)} {X Y : Tile d}

private theorem map_ref (X : Tile d) (s : Finset (Fin (d+1))) (A : E d →ᵃ[ℝ] E d)
    {D : Set (E d)} (hD : Convex ℝ D) (hv : ∀ i ∈ s, A (X.basis i) ∈ D) :
    MapsTo A (X.ref s) D := by
  have hsub : A '' X.ref s ⊆ D := by
    rw [Tile.ref,A.image_convexHull]
    apply convexHull_min _ hD
    rintro _ ⟨_,⟨i,hi,rfl⟩,rfl⟩
    exact hv i hi
  exact fun _ hx => hsub (mem_image_of_mem _ hx)

/-- Transport the affine base projections through a single old face,
even when the projections collapse an edge of the new simplex. -/
private theorem project_meeting (I J : Tile d) (h : I.Meets J)
    (X : Tile d) (s : Finset (Fin (d+1))) (U V : E d →ᵃ[ℝ] E d)
    (hv : ∀ i ∈ s, U (X.basis i) ∈ I.T.refCell ∧ V (X.basis i) ∈ J.T.refCell ∧
      I.T.forward (U (X.basis i)) = J.T.forward (V (X.basis i))) :
    EqOn (I.T.forward ∘ U) (J.T.forward ∘ V) (X.ref s) := by
  obtain ⟨a,t,hmeet,hlink⟩ := h
  obtain ⟨B,hB,he⟩ := hlink.1
  have hb (i : Fin (d+1)) (hi : i ∈ s) :
      U (X.basis i) ∈ I.ref a ∧ B (U (X.basis i)) = V (X.basis i) := by
    obtain ⟨hu,hv',heq⟩ := hv i hi
    have hface : I.T.forward (U (X.basis i)) ∈ I.face a := by
      rw [← hmeet]
      refine ⟨I.T.mapsForward hu,?_⟩
      rw [heq]
      exact J.T.mapsForward hv'
    obtain ⟨z,hz,hze⟩ := hface
    have ha : U (X.basis i) ∈ I.ref a := (I.inj (I.ref_sub a hz) hu hze) ▸ hz
    exact ⟨ha,J.inj (J.ref_sub t (hB.mapsTo ha)) hv' ((he ha).trans heq)⟩
  have hm : MapsTo U (X.ref s) (I.ref a) :=
    map_ref X s U (convex_convexHull ℝ _) (fun i hi => (hb i hi).1)
  have ha : EqOn (B.comp U) V (X.ref s) := by
    unfold Tile.ref
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨i,hi,rfl⟩
    exact (hb i hi).2
  intro x hx
  exact (he (hm hx)).symm.trans (congrArg J.T.forward (ha hx))

private def globalTime (j : Fin (2^m)) (W : E d →ᵃ[ℝ] E d × ℝ) :
    E d →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ (E d) (dyadicTime m j.val) +
    heightScale m • ((LinearMap.snd ℝ (E d) ℝ).toAffineMap.comp W)

private theorem globalTime_eq (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m))
    (W : E d →ᵃ[ℝ] E d × ℝ) (x : E d) : globalTime j W x = (F.place j (W x)).2 := by
  change dyadicTime m j.val + heightScale m * (W x).2 =
    dyadicTime m j.val + (W x).2 * heightScale m
  rw [mul_comm (heightScale m)]

/-- Matching physical vertices suffice for agreement of the exact
curved maps on a reference face. The layers, pivots, base facets and
reference bases may all differ. -/
theorem match_forward (hx : F.Models u j p b X) (hy : G.Models u l q c Y)
    (H : P.ShortHeight u L) (s : Finset (Fin (d+1))) (A : E d →ᵃ[ℝ] E d)
    (hv : ∀ i ∈ s, ∃ r, A (X.basis i) = Y.basis r ∧
      X.T.forward (X.basis i) = Y.T.forward (Y.basis r)) :
    EqOn (Y.T.forward ∘ A) X.T.forward (X.ref s) := by
  let W := F.param p b
  let Z := (G.param q c).comp A
  have hX : X.ref s ⊆ convexHull ℝ (range b) := by
    rw [← hx.ref_eq]
    exact X.ref_sub s
  have hY : MapsTo A (X.ref s) (convexHull ℝ (range c)) := by
    apply map_ref X s A (convex_convexHull ℝ _)
    intro i hi
    obtain ⟨r,hr,_⟩ := hv i hi
    rw [hr,hy.basis]
    exact subset_convexHull ℝ _ (mem_range_self _)
  have hW {x : E d} (h : x ∈ X.ref s) : W x ∈ F.product :=
    F.param_mem p b (hX h)
  have hZ {x : E d} (h : x ∈ X.ref s) : Z x ∈ G.product :=
    G.param_mem q c (hY h)
  have hm (i : Fin (d+1)) (hi : i ∈ s) : X.basis i ∈ X.ref s :=
    subset_convexHull ℝ _ (mem_image_of_mem _ hi)
  have hplace (i : Fin (d+1)) (hi : i ∈ s) :
      F.place j (W (X.basis i)) = G.place l (Z (X.basis i)) := by
    have h := hm i hi
    obtain ⟨r,hr,he⟩ := hv i hi
    have heq : X.T.forward (X.basis i) = Y.T.forward (A (X.basis i)) := by
      rw [hr]
      exact he
    exact H.normalized_injective
      (P.normalized_layer_subset m j (F.layer j (hW h)))
      (P.normalized_layer_subset m l (G.layer l (hZ h)))
      ((hx.eq (hX h)).symm.trans (heq.trans (hy.eq (hY h))))
  let U := (LinearMap.fst ℝ (E d) ℝ).toAffineMap.comp W
  let V := (LinearMap.fst ℝ (E d) ℝ).toAffineMap.comp Z
  have hbase : EqOn ((Tile.old Q m F.i).T.forward ∘ U)
      ((Tile.old Q m G.i).T.forward ∘ V) (X.ref s) := by
    apply project_meeting _ _ (Tile.old_meets Q m F.i G.i) X s U V
    intro i hi
    exact ⟨FixedChart.referenceFace_subset _ _ _ (hW (hm i hi)).1,
      FixedChart.referenceFace_subset _ _ _ (hZ (hm i hi)).1,
      congrArg Prod.fst (hplace i hi)⟩
  have htime : EqOn (globalTime j W) (globalTime l Z) (X.ref s) := by
    unfold Tile.ref
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨i,hi,rfl⟩
    exact (globalTime_eq F j W _).trans ((congrArg Prod.snd (hplace i hi)).trans
      (globalTime_eq G l Z _).symm)
  intro x h
  have hp : F.place j (W x) = G.place l (Z x) :=
    Prod.ext (hbase h) ((globalTime_eq F j W x).symm.trans
      ((htime h).trans (globalTime_eq G l Z x)))
  exact (hy.eq (hY h)).trans ((congrArg (P.normalizedFlow u) hp.symm).trans (hx.eq (hX h)).symm)

end RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet.Models
