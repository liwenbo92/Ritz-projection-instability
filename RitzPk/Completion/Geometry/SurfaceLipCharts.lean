import RitzPk.Completion.Geometry.MatchedSkeletonNull
import RitzPk.Completion.Geometry.PieceNormalBoundaryPaths
import RitzMain.Realization.ShortPathsLipschitz
import RitzMain.Realization.CappedFiniteSelectionLipschitz

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.SurfaceChart
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Metric InnerProductSpace
open scoped NNReal Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}
  {z : E d} (G : BoundaryGraph (D : Set (E d)) z)

def param (u : tangentSubspace G.axis) : E d :=
  chartPoint z G.axis u (G.height u)

theorem param_zero : param G 0 = z := by
  simp [param,chartPoint,G.height_zero]

theorem param_lip {M : ℝ≥0} (hG : LipschitzWith M G.height) :
    LipschitzWith (graphParameterFactor M) (param G) := by
  apply chartParameter_lipschitz z G.axis G.axis_unit
    (h := fun u : tangentSubspace G.axis => G.height u)
  apply LipschitzWith.of_dist_le_mul
  intro v w
  simpa only [Subtype.dist_eq] using hG.dist_le_mul (v : E d) (w : E d)

theorem param_frontier {M : ℝ≥0} (hG : LipschitzWith M G.height)
    (u : tangentSubspace G.axis) (hu : param G u ∈ ball z G.radius) :
    param G u ∈ frontier (D : Set (E d)) := by
  apply (G.frontier_iff_eq D.isOpen hG hu).mpr
  unfold param
  rw [normalCoord_chartPoint z G.axis G.axis_unit,
    ← tangentProjection_coe G.axis G.axis_unit,tangentProjection_chartPoint]

theorem tangent_finrank (n : E d) (hn : ‖n‖ = 1) :
    Module.finrank ℝ (tangentSubspace n) = d-1 := by
  let A : E d →ₗ[ℝ] ℝ := (innerSL ℝ n).toLinearMap
  have hs : Function.Surjective A := by
    intro t
    refine ⟨t • n,?_⟩
    change inner ℝ n (t • n) = t
    simp [inner_smul_right,real_inner_self_eq_norm_sq,hn]
  have h := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top] at h
  have hr : Module.finrank ℝ ℝ = 1 := by simp
  have he : Module.finrank ℝ (E d) = d := by simp [E]
  rw [hr,he] at h
  change Module.finrank ℝ (LinearMap.ker A) = d-1
  omega

/-- Every relative neighborhood of a graph point contains a set
whose tangential projection has strictly positive surface measure. -/
theorem patch_nonnull (hD : HasOneSidedLipschitzBoundary (D : Set (E d)))
    (hz : z ∈ frontier (D : Set (E d))) {U : Set (E d)} (hU : IsOpen U) (hzU : z ∈ U) :
    (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) (frontier (D : Set (E d)) ∩ U) ≠ 0 := by
  obtain ⟨H,M,hH⟩ := PieceNormal.exists_global_lipschitz_boundaryGraph hD hz
  let S := frontier (D : Set (E d)) ∩ U
  let π : E d → tangentSubspace H.axis := fun x => tangentProjection H.axis H.axis_unit (x-z)
  have hπ : LipschitzWith 1 π := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [π,dist_sub_right] using
      (tangentProjection_lipschitz H.axis H.axis_unit).dist_le_mul (x-z) (y-z)
  have hparam : Continuous (param H) := (param_lip H hH).continuous
  have hpre : (0 : tangentSubspace H.axis) ∈
      interior (π '' S) := by
    let V := param H ⁻¹' (ball z H.radius ∩ U)
    have hV : IsOpen V := (isOpen_ball.inter hU).preimage hparam
    have h0 : (0 : tangentSubspace H.axis) ∈ V := by
      change param H 0 ∈ ball z H.radius ∩ U
      rw [param_zero]
      exact ⟨mem_ball_self H.radius_pos,hzU⟩
    refine interior_maximal ?_ hV h0
    intro u hu
    refine ⟨param H u,⟨param_frontier H hH u hu.1,hu.2⟩,?_⟩
    exact tangentProjection_chartPoint z H.axis H.axis_unit u (H.height u)
  let μ : Measure (tangentSubspace H.axis) :=
    Measure.hausdorffMeasure (Module.finrank ℝ (tangentSubspace H.axis) : ℝ)
  have hpos : 0 < μ (π '' S) :=
    Measure.measure_pos_of_nonempty_interior μ ⟨0,hpre⟩
  intro hnull
  change (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) S = 0 at hnull
  have hπS : LipschitzOnWith 1 π S := hπ.lipschitzOnWith
  have h := hπS.hausdorffMeasure_image_le
    (show 0 ≤ ((d-1 : ℕ) : ℝ) from Nat.cast_nonneg _)
  unfold μ at hpos
  rw [tangent_finrank H.axis H.axis_unit] at hpos
  rw [hnull,mul_zero] at h
  exact (not_lt_of_ge h) hpos

/-- No assumption of facet coverage is hidden inside BoundaryFitted. -/
theorem actual_boundary_facet (hd : 2 ≤ d) (hD : HasOneSidedLipschitzBoundary (D : Set (E d)))
    (N : MappedMesh D) (hfit : N.BoundaryFitted)
    (hlip : ∀ i, ∃ K : ℝ≥0, LipschitzOnWith K (N.T i).forward (N.T i).refCell)
    (x : E d) (hx : x ∈ frontier (D : Set (E d))) :
    ∃ (i : Fin N.n) (s : Finset (Fin (d+1))), s.card = d ∧ N.physicalFace i s ⊆ frontier (D : Set (E d)) ∧
      x ∈ N.physicalFace i s := by
  classical
  let good (i : Fin N.n) (s : Finset (Fin (d+1))) :=
    s.card = d ∧ N.physicalFace i s ⊆ frontier (D : Set (E d))
  let F := ⋃ i, ⋃ s, ⋃ (_ : good i s), N.physicalFace i s
  have hF : IsClosed F := by
    apply isClosed_iUnion_of_finite
    intro i
    apply isClosed_iUnion_of_finite
    intro s
    apply isClosed_iUnion_of_finite
    intro _hg
    have hc : IsCompact (N.referenceFace i s) :=
      (s.finite_toSet.image (N.vertices i)).isCompact_convexHull ℝ
    exact (hc.image_of_continuousOn ((N.T i).forwardCont.mono
      (FixedChart.referenceFace_subset N i s))).isClosed
  let B := ⋃ i, ⋃ s : Finset (Fin (d+1)), ⋃ (_ : s.card < d), N.physicalFace i s
  have hB : (Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ)) B = 0 := by
    apply measure_iUnion_null
    intro i
    apply measure_iUnion_null
    intro s
    apply measure_iUnion_null
    intro hs
    obtain ⟨K,hK⟩ := hlip i
    exact Matched.hausdorff_image_null (hK.mono (FixedChart.referenceFace_subset N i s))
      (Nat.cast_nonneg _) (Matched.reference_face_hausdorff_null hd N i s hs)
  have hsub : frontier (D : Set (E d)) ∩ Fᶜ ⊆ B := by
    rintro y ⟨hy,hyF⟩
    obtain ⟨i,s,hys,hs⟩ := hfit y hy
    have hsne : s ≠ Finset.univ := by
      intro he
      rw [he,FixedChart.physicalFace_univ] at hs
      obtain ⟨v,hv⟩ := N.interiorsNonempty i
      have hf := hs (interior_subset hv)
      rw [D.isOpen.frontier_eq] at hf
      exact hf.2 (N.interiorsFit i hv)
    have hlt := Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ s) hsne)
    simp only [Finset.card_univ,Fintype.card_fin] at hlt
    by_cases he : s.card = d
    · exact (hyF (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨s,
        mem_iUnion.mpr ⟨⟨he,hs⟩,hys⟩⟩⟩)).elim
    · exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨s,mem_iUnion.mpr ⟨by omega,hys⟩⟩⟩
  have hxF : x ∈ F := by
    by_contra hn
    exact patch_nonnull hD hx hF.isOpen_compl hn (measure_mono_null hsub hB)
  obtain ⟨i,hi⟩ := mem_iUnion.mp hxF
  obtain ⟨s,hs⟩ := mem_iUnion.mp hi
  obtain ⟨hg,hxs⟩ := mem_iUnion.mp hs
  exact ⟨i,s,hg.1,hg.2,hxs⟩

theorem uniform_selection (hD : HasOneSidedLipschitzBoundary (D : Set (E d)))
    (hc : IsCompact (frontier (D : Set (E d)))) (K B : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (n : ℕ) (g : E d → ℝ) (a : Fin n → E d → ℝ),
      ContinuousOn g (frontier (D : Set (E d))) →
      (∀ x ∈ frontier (D : Set (E d)), ‖g x‖ ≤ (B : ℝ)) →
      (∀ i, LipschitzWith K (a i)) →
      (∀ x ∈ frontier (D : Set (E d)), ∃ i, g x = a i x) →
      LipschitzOnWith C g (frontier (D : Set (E d))) := by
  obtain ⟨R,M,hR,hcharts⟩ := PieceNormal.exists_uniform_lipschitz_boundaryGraphs hD hc
  let A := graphParameterFactor M
  have hA : (1 : ℝ) ≤ (A : ℝ) := one_le_graphParameterFactor M
  have hAp : 0 < (A : ℝ) := zero_lt_one.trans_le hA
  let δ : ℝ≥0 := ⟨R / (A : ℝ),(div_pos hR hAp).le⟩
  have hδ : 0 < δ := div_pos hR hAp
  refine ⟨max (K*A) (2*B/δ),?_⟩
  intro n g a hg hb ha hsel
  refine lipschitzOnWith_of_near_dist_of_norm_bound hδ ?_ hb
  intro x hx y hy hxy
  obtain ⟨H,hHR,hH⟩ := hcharts x hx
  have hδR : (δ : ℝ) ≤ R := div_le_self hR.le hA
  have hφ : LipschitzWith A (param H) := param_lip H hH
  let T := ball (0 : tangentSubspace H.axis) (δ : ℝ)
  have hT : MapsTo (param H) T (frontier (D : Set (E d))) := by
    intro v hv
    apply param_frontier H hH
    rw [mem_ball,hHR]
    have hv' : dist v 0 < R / (A : ℝ) := hv
    calc
      dist (param H v) x = dist (param H v) (param H 0) := by rw [param_zero]
      _ ≤ (A : ℝ)*dist v 0 := hφ.dist_le_mul _ _
      _ < R := by rw [mul_comm]; exact (lt_div_iff₀ hAp).mp hv'
  let u := tangentProjection H.axis H.axis_unit (y-x)
  have hu : dist 0 u ≤ dist x y := by
    rw [dist_zero_left,dist_comm x y,dist_eq_norm]
    exact tangentProjection_norm_le H.axis H.axis_unit (y-x)
  have huT : u ∈ T := by
    change u ∈ ball 0 (δ : ℝ)
    rw [mem_ball,dist_comm]
    exact hu.trans_lt hxy
  have hpu : param H u = y := by
    have hyball : y ∈ ball x H.radius := by
      rw [mem_ball,dist_comm,hHR]
      exact hxy.trans_le hδR
    have he := (H.frontier_iff_eq D.isOpen hH hyball).mp hy
    change x+tangentPart H.axis (y-x)+H.height (tangentPart H.axis (y-x)) • H.axis = y
    rw [← he]
    unfold tangentPart
    abel
  have hpaste : LipschitzOnWith (K*A) (g ∘ param H) T :=
    Suspension.finiteScalarSelection_lipschitzOn_convex
      (a := fun i => a i ∘ param H) (convex_ball _ _)
      (hg.comp hφ.continuous.continuousOn hT)
      (fun i => (ha i).comp hφ) (fun v hv => hsel _ (hT hv))
  have he := hpaste.dist_le_mul 0 (mem_ball_self (show 0 < (δ : ℝ) from hδ)) u huT
  rw [Function.comp_apply,Function.comp_apply,param_zero,hpu] at he
  exact he.trans (mul_le_mul_of_nonneg_left hu (K*A).coe_nonneg)

end RitzPk.Completion.Geometry.SurfaceChart
