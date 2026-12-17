import RitzPk.Completion.Geometry.SurfaceLipCharts
import RitzPk.Completion.Geometry.SurfaceLipParent
import RitzPk.Completion.Geometry.HostAffineCoordinates
import RitzPk.Completion.Geometry.HeightErrorBounds
import RitzPk.Completion.Core.CompatibleNodalAssembly

/-!
# Uniform physical Lipschitz estimates for the actual surface interpolants

The only auxiliary extension is of the input to a Lipschitz function
on ambient space. On each boundary facet the corresponding cellwise
nodal polynomial agrees with the specified trace by its vertex laws.
The cellwise branches need not be glued in the interior. Scalar shifts
may depend arbitrarily on the level without changing the estimate.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.SurfaceParent
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric CompatibleNodal
open scoped NNReal Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem forward_lipschitz {R : FixedRealization D} {N : MappedMesh D}
    (S : FixedRefinement R N) (i : Fin N.n) :
    ∃ K : ℝ≥0, LipschitzOnWith K (N.T i).forward (N.T i).refCell := by
  obtain ⟨A,hA⟩ := (S.reference i).lipschitzWith_of_finiteDimensional
  let j := S.parent i
  let L : ℝ≥0 := ⟨R.chartBound j,(R.chartBiLipschitz j).1.le⟩
  refine ⟨L*A,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  rw [S.forwardIdentity i hx,S.forwardIdentity i hy,NNReal.coe_mul,mul_assoc]
  exact ((R.chartBiLipschitz j).2 _ (S.referenceInto i hx) _ (S.referenceInto i hy)).2.trans
    (mul_le_mul_of_nonneg_left (hA.dist_le_mul x y) L.coe_nonneg)

/-- The affine branch is expressed in the *original* reference
coordinates before estimating it. No common inverse constant for the
fine reference maps is asserted. -/
theorem piece_in_parent {R : FixedRealization D} {N : MappedMesh D}
    (S : FixedRefinement R N) (f : E d → ℝ) (i : Fin N.n) :
    ∃ a : E d →ᵃ[ℝ] ℝ, EqOn (piece N f i)
      (a ∘ (R.mesh.T (S.parent i)).inverse) (N.T i).cell := by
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
  refine ⟨(referencePiece N f i).comp e.symm.toAffineMap,?_⟩
  intro x hx
  have hc : (R.mesh.T (S.parent i)).inverse x = e ((N.T i).inverse x) := by
    change _ = e.toAffineMap ((N.T i).inverse x)
    rw [he]
    exact (S.subdivision 1).coordinate i x hx
  change referencePiece N f i ((N.T i).inverse x) =
    referencePiece N f i (e.symm ((R.mesh.T (S.parent i)).inverse x))
  rw [hc,e.symm_apply_apply]

theorem piece_interval (N : MappedMesh D) (f : E d → ℝ) (i : Fin N.n)
    {a b : ℝ} (h : ∀ v, f (physicalVertex N i v) ∈ Icc a b)
    {x : E d} (hx : x ∈ (N.T i).cell) : piece N f i x ∈ Icc a b := by
  have hsub : referencePiece N f i '' (N.T i).refCell ⊆ Icc a b := by
    rw [N.refSimplex i,(referencePiece N f i).image_convexHull]
    apply convexHull_min _ (convex_Icc _ _)
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    rw [referencePiece_vertex]
    exact h v
  exact hsub (mem_image_of_mem _ ((N.T i).mapsInverse hx))

theorem piece_oscillation (N : MappedMesh D) {f : E d → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (i : Fin N.n)
    (x : E d) (hx : x ∈ (N.T i).cell) (y : E d) (hy : y ∈ (N.T i).cell) :
    dist (piece N f i x) (piece N f i y) ≤ 2*(L : ℝ)*diam (N.T i).cell := by
  let r := (L : ℝ)*diam (N.T i).cell
  have hv (v : Fin (d+1)) : f (physicalVertex N i v) ∈ Icc (f x-r) (f x+r) := by
    have h : dist (f (physicalVertex N i v)) (f x) ≤ r :=
      (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        (dist_le_diam_of_mem (N.T i).compactCell.isBounded (physicalVertex_mem N i v) hx)
        L.coe_nonneg)
    rw [Real.dist_eq] at h
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    exact ⟨by linarith,by linarith⟩
  obtain ⟨hx₁,hx₂⟩ := piece_interval N f i hv hx
  obtain ⟨hy₁,hy₂⟩ := piece_interval N f i hv hy
  rw [Real.dist_eq,mul_assoc]
  change |piece N f i x - piece N f i y| ≤ 2*r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The maximum is taken over the original finite labels only. -/
theorem all_pieces (hd : 0 < d) (R : FixedRealization D) {κ : ℝ} (hκ : 0 < κ)
    (L : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ (N : MappedMesh D), FixedRefinement R N → N.ShapeBound κ →
      ∀ f : E d → ℝ, LipschitzWith L f → ∀ i,
        LipschitzOnWith K (piece N f i) (N.T i).cell := by
  classical
  choose K hK using fun i => chart_bound hd R i hκ L
  refine ⟨Finset.univ.sup K,?_⟩
  intro N S hs f hf i
  obtain ⟨a,ha⟩ := piece_in_parent S f i
  obtain ⟨z,hz⟩ := N.interiorsNonempty i
  have h := hK (S.parent i) (N.T i).cell a ((S.subdivision 1).subset i)
    ⟨z,interior_subset hz⟩ (hs i).1 (hs i).2 (by
      intro x hx y hy
      have ho := piece_oscillation N hf i x hx y hy
      rw [ha hx,ha hy] at ho
      exact ho)
  have hle : K (S.parent i) ≤ Finset.univ.sup K := Finset.le_sup (Finset.mem_univ _)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [ha hx,ha hy]
  exact (h.weaken hle).dist_le_mul x hx y hy

end RitzPk.Completion.Geometry.SurfaceParent

namespace RitzPk.Completion.Geometry.SurfaceP1Hierarchy
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric CompatibleNodal
open scoped NNReal Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)} (Q : SurfaceP1Hierarchy D)

/-- Exact identification of the given nodal trace on every actual
boundary point, including contacts only listed as lower faces. -/
theorem physical_selection (hd : 2 ≤ d) (hD : HasOneSidedLipschitzBoundary (D : Set (E d)))
    (m : ℕ) {b f : E d → ℝ} (hbf : EqOn b f (frontier (D : Set (E d))))
    (x : E d) (hx : x ∈ frontier (D : Set (E d))) :
    ∃ i, x ∈ ((Q.mesh m).T i).cell ∧ Q.nodal m b x = piece (Q.mesh m) f i x := by
  let N := Q.mesh m
  obtain ⟨i,s,hs,hfront,hface⟩ := SurfaceChart.actual_boundary_facet hd hD N
    (Q.boundary m) (SurfaceParent.forward_lipschitz (Q.unchanged m)) x hx
  obtain ⟨a,ha⟩ := (Q.affine m b).2 i s hs hfront
  have he : EqOn a (referencePiece N f i) (N.referenceFace i s) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨v,hv,rfl⟩
    have hvr : N.vertices i v ∈ N.referenceFace i s :=
      subset_convexHull ℝ _ (mem_image_of_mem _ hv)
    have hvp : physicalVertex N i v ∈ frontier (D : Set (E d)) :=
      hfront ⟨_,hvr,rfl⟩
    rw [referencePiece_vertex]
    exact (ha _ hvr).symm.trans ((Q.nodalValues m b i v hvp).trans (hbf hvp))
  obtain ⟨u,hu,rfl⟩ := hface
  have huref := FixedChart.referenceFace_subset N i s hu
  refine ⟨i,(N.T i).mapsForward huref,?_⟩
  change Q.nodal m b ((N.T i).forward u) =
    referencePiece N f i ((N.T i).inverse ((N.T i).forward u))
  rw [(N.T i).leftInverse huref]
  exact (ha u hu).trans (he hu)

/-- The physical bound also works with a merely one-sided Lipschitz
boundary whenever the specified surface hierarchy is supplied. -/
theorem uniform_nodal_lipschitz_of_graph (hd : 2 ≤ d)
    (hD : HasOneSidedLipschitzBoundary (D : Set (E d))) (b : E d → ℝ) {L : ℝ≥0}
    (hb : LipschitzOnWith L b (frontier (D : Set (E d)))) :
    ∃ C : ℝ≥0, ∀ m, LipschitzOnWith C (Q.nodal m b) (frontier (D : Set (E d))) := by
  obtain ⟨f,hf,hbf⟩ := hb.extend_real
  have hbounded := Q.initial.mesh.bounded
  obtain ⟨B,hB⟩ := hbounded.isCompact_closure.exists_bound_of_continuousOn
    hf.continuous.continuousOn
  obtain ⟨K,hK⟩ := SurfaceParent.all_pieces (by omega : 0 < d)
    Q.initial.toFixedRealization Q.shape_pos L
  obtain ⟨C,hC⟩ := SurfaceChart.uniform_selection hD (frontier_isCompact hbounded)
    K ⟨|B|,abs_nonneg _⟩
  refine ⟨C,?_⟩
  intro m
  let N := Q.mesh m
  choose g hg he using fun i => (hK N (Q.unchanged m) (Q.shapes m) f hf i).extend_real
  refine hC N.n (Q.nodal m b) g (Q.affine m b).1 ?_ hg ?_
  · intro x hx
    obtain ⟨i,hi,hxg⟩ := Q.physical_selection hd hD m hbf x hx
    rw [hxg]
    have hv (v : Fin (d+1)) : ‖f (physicalVertex N i v)‖ ≤ |B| := by
      refine le_trans ?_ (le_abs_self B)
      apply hB
      rw [N.cover]
      exact mem_iUnion.mpr ⟨i,physicalVertex_mem N i v⟩
    have hri : (N.T i).inverse x ∈ convexHull ℝ (range (referenceBasis N i)) := by
      rw [referenceBasis_hull]
      exact (N.T i).mapsInverse hi
    exact AffineInterpolation.nodal_norm_le (referenceBasis N i) (f ∘ physicalVertex N i)
      hri hv
  · intro x hx
    obtain ⟨i,hi,hxg⟩ := Q.physical_selection hd hD m hbf x hx
    exact ⟨i,hxg.trans (he i hi)⟩

theorem uniform_nodal_lipschitz (hd : 2 ≤ d)
    (hD : HasOneSidedRegularBoundary (D : Set (E d)) 2) (b : E d → ℝ) {L : ℝ≥0}
    (hb : LipschitzOnWith L b (frontier (D : Set (E d)))) :
    ∃ C : ℝ≥0, ∀ m, LipschitzOnWith C (Q.nodal m b) (frontier (D : Set (E d))) := by
  refine Q.uniform_nodal_lipschitz_of_graph hd ?_ b hb
  intro z hz
  have hC2 : HasOneSidedC2Boundary (D : Set (E d)) := by
    intro x hx
    obtain ⟨H,hH⟩ := hD x hx
    exact ⟨H,by simpa using hH⟩
  obtain ⟨G,M,hG⟩ := hC2.exists_lipschitz_boundaryGraph hz
  exact ⟨G,M,hG.lipschitzOnWith⟩

theorem uniform_shifted_lipschitz (hd : 2 ≤ d)
    (hD : HasOneSidedRegularBoundary (D : Set (E d)) 2) (b : E d → ℝ) {L : ℝ≥0}
    (hb : LipschitzOnWith L b (frontier (D : Set (E d)))) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (s : ℝ), LipschitzOnWith C (fun x => Q.nodal m b x - s)
      (frontier (D : Set (E d))) := by
  obtain ⟨C,hC⟩ := Q.uniform_nodal_lipschitz hd hD b hb
  refine ⟨C,?_⟩
  intro m s
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [dist_sub_right] using (hC m).dist_le_mul x hx y hy

end RitzPk.Completion.Geometry.SurfaceP1Hierarchy
