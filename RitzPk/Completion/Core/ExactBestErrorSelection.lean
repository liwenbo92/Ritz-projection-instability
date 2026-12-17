import RitzPk.Completion.Geometry.HeightBestSelection
import RitzPk.Completion.Geometry.HeightSurplusTail
import RitzPk.Completion.Geometry.FixedChartTopology
import Mathlib.Topology.Order.Lattice

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.SurfaceP1Hierarchy
open RitzMain.Analysis.Sobolev Set Metric
open scoped NNReal

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)} (Q : SurfaceP1Hierarchy D)

/-- All vertex values of the trace lie in the same scalar interval
around the value at the query point. Affineness propagates the interval
across the reference facet, even for a curved physical face. -/
theorem nodal_facet_lipschitz (b : E d → ℝ) {L : ℝ≥0}
    (hb : LipschitzOnWith L b (frontier (D : Set (E d)))) (m : ℕ)
    (i : Fin (Q.mesh m).n) (s : Finset (Fin (d+1))) (hs : s.card = d)
    (hf : (Q.mesh m).physicalFace i s ⊆ frontier (D : Set (E d)))
    (x : E d) (hx : x ∈ (Q.mesh m).physicalFace i s) :
    Q.nodal m b x ∈ Icc (b x - (L : ℝ)*Q.b*heightScale m)
      (b x + (L : ℝ)*Q.b*heightScale m) := by
  let M := Q.mesh m
  let F := (M.T i).forward
  let E₀ := (L : ℝ)*Q.b*heightScale m
  obtain ⟨a,ha⟩ := (Q.affine m b).2 i s hs hf
  have hcell (y : E d) (hy : y ∈ M.physicalFace i s) : y ∈ (M.T i).cell := by
    obtain ⟨w,hw,rfl⟩ := hy
    exact (M.T i).mapsForward (FixedChart.referenceFace_subset M i s hw)
  have hvert : a '' (M.vertices i '' (s : Set (Fin (d+1)))) ⊆
      Icc (b x - E₀) (b x + E₀) := by
    rintro y ⟨w,⟨j,hj,rfl⟩,rfl⟩
    have hjr : M.vertices i j ∈ M.referenceFace i s :=
      subset_convexHull ℝ _ (mem_image_of_mem _ hj)
    have hjp : F (M.vertices i j) ∈ M.physicalFace i s := ⟨_,hjr,rfl⟩
    have hd : dist (F (M.vertices i j)) x ≤ Q.b * heightScale m :=
      (dist_le_diam_of_mem (M.T i).compactCell.isBounded
        (hcell _ hjp) (hcell _ hx)).trans (Q.sizes m i).2
    have herr : |b (F (M.vertices i j)) - b x| ≤ E₀ := by
      rw [← Real.dist_eq]
      exact (hb.dist_le_mul _ (hf hjp) _ (hf hx)).trans
        ((mul_le_mul_of_nonneg_left hd L.coe_nonneg).trans_eq (mul_assoc _ _ _).symm)
    have hval : a (M.vertices i j) = b (F (M.vertices i j)) :=
      (ha _ hjr).symm.trans (Q.nodalValues m b i j (hf hjp))
    rw [hval]
    obtain ⟨hl,hu⟩ := abs_le.mp herr
    exact ⟨by linarith,by linarith⟩
  have hface : a '' M.referenceFace i s ⊆ Icc (b x - E₀) (b x + E₀) := by
    unfold MappedMesh.referenceFace
    rw [a.image_convexHull]
    exact convexHull_min hvert (convex_Icc _ _)
  obtain ⟨y,hy,rfl⟩ := hx
  rw [ha y hy]
  exact hface (mem_image_of_mem _ hy)

/-- A genuine continuous trace candidate, without any condition on the
relative position of lower faces and complete boundary facets. -/
theorem bestError_of_facet_bound (b : E d → ℝ)
    (hb : ContinuousOn b (frontier (D : Set (E d)))) (m : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hfacet : ∀ (i : Fin (Q.mesh m).n) (s : Finset (Fin (d+1))), s.card = d →
      (Q.mesh m).physicalFace i s ⊆ frontier (D : Set (E d)) →
      ∀ x ∈ (Q.mesh m).physicalFace i s, Q.nodal m b x ∈ Icc (b x - δ) (b x + δ)) :
    Q.bestError b m ≤ δ := by
  let v := fun x => max (b x - δ) (min (Q.nodal m b x) (b x + δ))
  unfold bestError
  apply csInf_le (Q.bestError_candidates_bddBelow b m)
  refine ⟨hδ,v,⟨?_,?_⟩,?_⟩
  · have hc : ContinuousOn (fun _ : E d => δ) (frontier (D : Set (E d))) :=
      continuousOn_const
    exact (hb.sub hc).sup ((Q.affine m b).1.inf (hb.add hc))
  · intro i s hs hf
    obtain ⟨a,ha⟩ := (Q.affine m b).2 i s hs hf
    refine ⟨a,?_⟩
    intro y hy
    have h := hfacet i s hs hf
      (((Q.mesh m).T i).forward y) ⟨y,hy,rfl⟩
    unfold v
    rw [min_eq_left h.2,max_eq_right h.1]
    exact ha y hy
  · intro x _
    have hl : b x - δ ≤ v x := le_max_left _ _
    have hu : v x ≤ b x + δ := max_le (by linarith) (min_le_right _ _)
    change |b x - v x| ≤ δ
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bestError_lipschitz (b : E d → ℝ) {L : ℝ≥0}
    (hb : LipschitzOnWith L b (frontier (D : Set (E d)))) (m : ℕ) :
    Q.bestError b m ≤ (L : ℝ)*Q.b*heightScale m := by
  let δ := (L : ℝ)*Q.b*heightScale m
  have hδ : 0 ≤ δ :=
    mul_nonneg (mul_nonneg L.coe_nonneg Q.b_pos.le) (heightScale_pos m).le
  exact Q.bestError_of_facet_bound b hb.continuousOn m δ hδ (Q.nodal_facet_lipschitz b hb m)

theorem bestWithSafety_lipschitz (b : E d → ℝ) {L : ℝ≥0}
    (hb : LipschitzOnWith L b (frontier (D : Set (E d)))) (m : ℕ) :
    Q.bestWithSafety b m ≤ ((L : ℝ)*Q.b + 1)*heightScale m := by
  have hu : heightScale m ≤ 1 := by
    unfold heightScale
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hs : (heightScale m)^2 ≤ heightScale m := by
    rw [sq]
    exact mul_le_of_le_one_right (heightScale_pos m).le hu
  rw [bestWithSafety,add_mul,one_mul]
  exact add_le_add (Q.bestError_lipschitz b hb m) hs

/-- The next height pays for both secants even when the actual
nodal surplus is zero. Only summability of the real tail is used. -/
theorem surplusShiftedHeight_secants (hD : Bornology.IsBounded (D : Set (E d)))
    (b : E d → ℝ) (hs : Summable (Q.surplus b))
    {A Cext cclr : ℝ} (hC : 0 ≤ Cext) (hc : 0 < cclr)
    (hmargin : 2*Cext/cclr + 1 < A) (m : ℕ)
    (x : E d) (hx : x ∈ frontier (D : Set (E d))) :
    Cext * ((heightScale m)^2 + (heightScale (m+1))^2) <
      cclr * (Q.surplusShiftedHeight b A (m+1) x - Q.surplusShiftedHeight b A m x) := by
  have hinc := Q.surplusShiftedHeight_increment hD b hs A m x hx
  rw [heightScale_succ]
  exact (two_secant_safety A Cext cclr _ hC hc (heightScale_pos m) hmargin).trans_le
    (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (Q.surplus_nonneg b m)).trans hinc) hc.le)

end RitzPk.Completion.Geometry.SurfaceP1Hierarchy
