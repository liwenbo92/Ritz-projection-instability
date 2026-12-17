import RitzPk.ObstacleDomain
import RitzPk.Completion.Geometry.ScalarImplicit
import RitzPk.Completion.Geometry.HolderImplicit
import RitzPk.Completion.Public.FlowHeightC1

/-! One-sided graph charts from the negative side of a C1 submersion.
The implicit function theorem supplies the height and positivity of the
normal derivative fixes the strict side of the chart. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle
open Set Metric RitzMain.Analysis.Sobolev MeasureTheory RitzPk.Completion
open scoped Classical Topology RealInnerProductSpace

variable {d : ℕ} {i j : Fin d} {α : ℝ}

open RitzMain.Geometry Filter Completion.Geometry

theorem graph_chart_jet {f : E d → ℝ} (hf : ContDiff ℝ 1 f) {z n : E d}
    (hn : ‖n‖ = 1) (hz : f z = 0) (hp : 0 < fderiv ℝ f z n) :
    ∃ G : BoundaryGraph {x | f x < 0} z,
      ContDiffOn ℝ 1 G.height (ball 0 G.radius) ∧
    ∀ a : ℝ, 0 < a → a ≤ 1 → HolderJet a f z → HolderJet a G.height 0 := by
  let F := fun p : E d × ℝ => f (z+p.1+p.2 • n)
  have hF : ContDiff ℝ 1 F :=
    hf.comp ((contDiff_const.add contDiff_fst).add (contDiff_snd.smul contDiff_const))
  have line (y : E d) (t : ℝ) : deriv (fun s => F (y,s)) t =
      fderiv ℝ f (z+y+t • n) n := by
    have ht : HasDerivAt (fun s : ℝ => z+y+s • n) n t := by
      simpa using ((hasDerivAt_id' t).smul_const n).const_add (z+y)
    exact ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t ht).deriv
  obtain ⟨g,hg,hg0,he,_⟩ := Completion.Geometry.scalar_implicit_graph_of_order
    (by simp : (1:WithTop ℕ∞) ≠ 0) F 0 0 hF.contDiffAt (by simp [F,hz])
    (by rw [line];simpa using hp.ne')
  have hpos : ∀ᶠ p : E d × ℝ in 𝓝 (0,0), 0 < fderiv ℝ f (z+p.1+p.2 • n) n :=
    (((hf.continuous_fderiv one_ne_zero).comp (show Continuous
      (fun p : E d × ℝ => z+p.1+p.2 • n) by fun_prop)).clm_apply
        (continuous_const (y:=n))).continuousAt.eventually
          (Ioi_mem_nhds (by simpa using hp))
  obtain ⟨r,hr,hp'⟩ := Metric.mem_nhds_iff.mp hpos
  have hsmall : ∀ᶠ y in 𝓝 (0:E d), g y ∈ ball (0:ℝ) r :=
    hg.continuousAt.eventually (isOpen_ball.mem_nhds (by rw [hg0];exact mem_ball_self hr))
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp ((he.and hsmall).and (hg.eventually (by norm_num)))
  refine ⟨⟨min s r,lt_min hs hr,n,hn,g,hg0,hg.continuousAt,?_⟩,?_,?_⟩
  · intro x hx
    let y := tangentPart n (x-z)
    let t := inner ℝ n (x-z)
    rw [mem_ball,dist_eq_norm,lt_min_iff] at hx
    have hy : ‖y‖ ≤ ‖x-z‖ := norm_tangentPart_le hn _
    have hy' := hs' (show y ∈ ball (0:E d) s by
      rw [mem_ball,dist_zero_right];exact hy.trans_lt hx.1)
    have ht : t ∈ ball (0:ℝ) r := by
      rw [mem_ball,dist_zero_right,Real.norm_eq_abs]
      exact (abs_real_inner_le_norm n _).trans_lt (by rw [hn,one_mul];exact hx.2)
    have hm : StrictMonoOn (fun t => F (y,t)) (ball (0:ℝ) r) := by
      apply strictMonoOn_of_deriv_pos (convex_ball _ _)
        ((hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      intro a ha
      change 0 < deriv (fun s => F (y,s)) a
      rw [line]
      apply hp' (show (y,a) ∈ ball (0,0) r by
        rw [mem_ball,Prod.dist_eq,max_lt_iff]
        exact ⟨by simpa using hy.trans_lt hx.2,show a ∈ ball (0:ℝ) r from interior_subset ha⟩)
    have h0 : F (y,g y) = 0 := hy'.1.1
    have h1 : F (y,t) = f x := by
      unfold F y t tangentPart
      congr 1
      dsimp
      abel
    change f x < 0 ↔ t < g y
    rw [←h1,←h0]
    exact hm.lt_iff_lt ht hy'.1.2
  · intro y hy
    exact (hs' (ball_subset_ball (min_le_left _ _) hy)).2.contDiffWithinAt

  · intro a ha ha1 hj
    let map := fun p : E d × ℝ => z+p.1+p.2 • n
    have hc : ContDiff ℝ 2 map := (contDiff_const.add contDiff_fst).add
      (contDiff_snd.smul contDiff_const)
    have hf' : HolderJet a f (map (0,0)) := by simpa [map] using hj
    have hfj : HolderJet a F (0,0) := hf'.comp (HolderJet.of_C2 hc.contDiffAt ha ha1) ha
    exact implicit_graph_holderJet ha hfj (by rw [line];simpa using hp.ne') hg hg0 he

theorem graph_chart {f : E d → ℝ} (hf : ContDiff ℝ 1 f) {z n : E d}
    (hn : ‖n‖ = 1) (hz : f z = 0) (hp : 0 < fderiv ℝ f z n) :
    ∃ G : BoundaryGraph {x | f x < 0} z,
      ContDiffOn ℝ 1 G.height (ball 0 G.radius) := by
  obtain ⟨G,h,_⟩ := graph_chart_jet hf hn hz hp
  exact ⟨G,h⟩

theorem Profile.regular (P : Profile) (hij : i ≠ j) :
    HasOneSidedRegularBoundary (P.domain i j : Set (E d)) 1 := by
  intro z hz
  have hz' := (P.frontier_iff hij).mp hz
  obtain ⟨hn,_⟩ := (P.normal_spec hij).1 z hz
  refine graph_chart (P.level_smooth i j) hn hz' ?_
  have h := norm_pos_iff.mpr (P.gradient_ne hij hz')
  rw [←inner_gradient_left,Profile.normal,inner_smul_right,real_inner_self_eq_norm_sq]
  positivity

theorem Profile.one_sided (P : Profile) (hij : i ≠ j) :
    HasOneSidedLipschitzBoundary (P.domain i j : Set (E d)) :=
  Public.oneSided_lipschitz_of_C1 (P.regular hij)

end RitzPk.Obstacle
