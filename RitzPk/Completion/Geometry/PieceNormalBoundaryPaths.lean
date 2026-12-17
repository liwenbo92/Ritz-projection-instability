import RitzPk.Completion.Core.Domains
import RitzMain.Realization.UniformPerturbedBoundaryCharts

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PieceNormal
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric InnerProductSpace
open scoped Topology NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Extend the already Lipschitz graph height without changing the chart
on its original ball. This does not assert differentiability of a join. -/
theorem exists_global_lipschitz_boundaryGraph
    (hΩ : HasOneSidedLipschitzBoundary (Ω : Set (E d)))
    {z : E d} (hz : z ∈ frontier (Ω : Set (E d))) :
    ∃ (G : BoundaryGraph (Ω : Set (E d)) z) (M : ℝ≥0),
      LipschitzWith M G.height := by
  obtain ⟨G,M,hG⟩ := hΩ z hz
  obtain ⟨f,hf,heq⟩ := hG.extend_real
  let H : BoundaryGraph (Ω : Set (E d)) z :=
    { G with
      height := f
      height_zero := (heq (mem_ball_self G.radius_pos)).symm.trans G.height_zero
      height_continuous := hf.continuous.continuousAt
      mem_iff := by
        intro x hx
        have hx0 : x-z ∈ ball (0 : E d) G.radius := by
          simpa only [mem_ball,dist_eq_norm,sub_zero] using hx
        have ht := tangentPart_mem_ball G.axis_unit hx0
        rw [← heq ht]
        exact G.mem_iff x hx }
  exact ⟨H,M,hf⟩

/-- The finite chart choice is made before either boundary point. -/
theorem exists_uniform_lipschitz_boundaryGraphs
    (hΩ : HasOneSidedLipschitzBoundary (Ω : Set (E d)))
    (hcompact : IsCompact (frontier (Ω : Set (E d)))) :
    ∃ (R : ℝ) (M : ℝ≥0), 0 < R ∧
      ∀ z ∈ frontier (Ω : Set (E d)),
        ∃ G : BoundaryGraph (Ω : Set (E d)) z,
          G.radius = R ∧ LipschitzWith M G.height := by
  classical
  rcases eq_empty_or_nonempty (frontier (Ω : Set (E d))) with hEmpty | hNonempty
  · refine ⟨1,0,zero_lt_one,fun z hz => ?_⟩
    rw [hEmpty] at hz
    exact (notMem_empty _ hz).elim
  choose G K hK using fun z : frontier (Ω : Set (E d)) =>
    exists_global_lipschitz_boundaryGraph hΩ z.property
  let U (z : frontier (Ω : Set (E d))) := ball (z : E d) ((G z).radius/2)
  have hcover : frontier (Ω : Set (E d)) ⊆ ⋃ z, U z := by
    intro x hx
    exact mem_iUnion.mpr
      ⟨⟨x,hx⟩,mem_ball_self (half_pos (G ⟨x,hx⟩).radius_pos)⟩
  obtain ⟨s,hs⟩ := hcompact.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  have hsN : s.Nonempty := by
    obtain ⟨x,hx⟩ := hNonempty
    obtain ⟨z,hz⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hzs,_⟩ := mem_iUnion.mp hz
    exact ⟨z,hzs⟩
  let R := s.inf' hsN (fun z => (G z).radius/2)
  have hR : 0 < R :=
    (Finset.lt_inf'_iff hsN (f := fun z => (G z).radius/2)).mpr
      (fun z _ => half_pos (G z).radius_pos)
  refine ⟨R,s.sup K,hR,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := mem_iUnion.mp (hs hx)
  obtain ⟨hzs,hUx⟩ := mem_iUnion.mp hz
  obtain ⟨H,_haxis,hHr,hH⟩ :=
    (G z).exists_lipschitz_recentered Ω.isOpen (hK z) hx hUx
  have hRle : R ≤ H.radius := by
    rw [hHr]
    exact Finset.inf'_le (fun z => (G z).radius/2) hzs
  exact ⟨H.restrictRadius R hR hRle,rfl,hH.weaken (Finset.le_sup hzs)⟩

/-- A controlled compact connected set on the actual frontier. This is
exactly the geometric input needed by finite closed-cover pasting; its
proof does not assert that the curve crosses each piece finitely often. -/
theorem exists_small_connected_boundary_set
    (hΩ : HasOneSidedLipschitzBoundary (Ω : Set (E d)))
    (hcompact : IsCompact (frontier (Ω : Set (E d)))) :
    ∃ C r : ℝ, 1 ≤ C ∧ 0 < r ∧
      ∀ x ∈ frontier (Ω : Set (E d)),
      ∀ p ∈ frontier (Ω : Set (E d)), dist x p < r →
        ∃ S : Set (E d), IsCompact S ∧ IsPreconnected S ∧
          x ∈ S ∧ p ∈ S ∧ S ⊆ frontier (Ω : Set (E d)) ∧
          ∀ z ∈ S, dist x z ≤ C*dist x p := by
  obtain ⟨R,M,hR,hcharts⟩ := exists_uniform_lipschitz_boundaryGraphs hΩ hcompact
  let C : ℝ := graphParameterFactor M
  have hC : 1 ≤ C := one_le_graphParameterFactor M
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  refine ⟨C,R/C,hC,div_pos hR hCpos,?_⟩
  intro x hx p hp hxp
  obtain ⟨G,hGR,hG⟩ := hcharts x hx
  have hsmall : C*dist x p < G.radius := by
    rw [hGR]
    have h := (lt_div_iff₀ hCpos).mp hxp
    simpa only [mul_comm] using h
  have hpball : p ∈ ball x G.radius := by
    have hle : dist x p ≤ C*dist x p :=
      by simpa only [one_mul] using mul_le_mul_of_nonneg_right hC dist_nonneg
    simpa only [mem_ball,dist_comm] using hle.trans_lt hsmall
  let u := tangentProjection G.axis G.axis_unit (p-x)
  let φ : tangentSubspace G.axis → E d :=
    fun v => chartPoint x G.axis v (G.height v)
  have hheight : LipschitzWith M (fun v : tangentSubspace G.axis => G.height v) := by
    apply LipschitzWith.of_dist_le_mul
    intro v w
    simpa only [Subtype.dist_eq] using hG.dist_le_mul (v : E d) (w : E d)
  have hφ : LipschitzWith (graphParameterFactor M) φ :=
    chartParameter_lipschitz x G.axis G.axis_unit hheight
  have hφ0 : φ 0 = x := by simp [φ,chartPoint,G.height_zero]
  have hφu : φ u = p := by
    have hn := (G.frontier_iff_eq Ω.isOpen hG hpball).mp hp
    change x+(u : E d)+G.height (u : E d) • G.axis = p
    change x+tangentPart G.axis (p-x)+
      G.height (tangentPart G.axis (p-x)) • G.axis = p
    rw [← hn]
    unfold tangentPart
    abel
  let γ : ℝ → E d := fun t => φ (t • u)
  have hγ : Continuous γ :=
    hφ.continuous.comp (continuous_id.smul continuous_const)
  have hγ0 : γ 0 = x := by simpa only [γ,zero_smul] using hφ0
  have hγ1 : γ 1 = p := by simpa only [γ,one_smul] using hφu
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      dist x (γ t) ≤ C*dist x p := by
    have ht' : ‖t • u‖ ≤ ‖u‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg u)).trans_eq (one_mul _)
    have hu : ‖u‖ ≤ dist x p := by
      simpa only [u,dist_eq_norm,norm_sub_rev] using
        tangentProjection_norm_le G.axis G.axis_unit (p-x)
    calc
      dist x (γ t) = dist (φ (t • u)) (φ 0) := by rw [hφ0,dist_comm]
      _ ≤ C*dist (t • u) 0 := hφ.dist_le_mul _ _
      _ ≤ C*dist x p := by
        rw [dist_zero_right]
        exact mul_le_mul_of_nonneg_left (ht'.trans hu) hCpos.le
  have hfront (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      γ t ∈ frontier (Ω : Set (E d)) := by
    have hball : γ t ∈ ball x G.radius := by
      simpa only [mem_ball,dist_comm] using (hbound t ht).trans_lt hsmall
    apply (G.frontier_iff_eq Ω.isOpen hG hball).mpr
    change inner ℝ G.axis (chartPoint x G.axis (t • u) (G.height (t • u)) - x) =
      G.height (tangentPart G.axis
        (chartPoint x G.axis (t • u) (G.height (t • u)) - x))
    rw [normalCoord_chartPoint x G.axis G.axis_unit,
      ← tangentProjection_coe G.axis G.axis_unit,tangentProjection_chartPoint]
    rfl
  refine ⟨γ '' Icc (0 : ℝ) 1,isCompact_Icc.image hγ,
    isPreconnected_Icc.image γ hγ.continuousOn,?_,?_,?_,?_⟩
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,hγ0⟩
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,hγ1⟩
  · rintro z ⟨t,ht,rfl⟩
    exact hfront t ht
  · rintro z ⟨t,ht,rfl⟩
    exact hbound t ht

end RitzPk.Completion.Geometry.PieceNormal
