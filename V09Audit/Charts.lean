import V09Audit.Background

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.V09Audit
open RitzMain.Geometry.Collar RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Metric Completion Completion.Public Completion.Geometry
open scoped Classical Topology NNReal
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
open MacroModulus

def GraphModulus (Ω : TopologicalSpace.Opens (E d)) (μ : ℝ → ℝ) : Prop :=
  ∃ (s : Finset (frontier (Ω : Set (E d))))
    (G : ∀ i : ↥s, BoundaryGraph (Ω : Set (E d)) i.val.val),
    frontier (Ω : Set (E d)) ⊆ ⋃ i, ball i.val.val ((G i).radius/2) ∧
    ∀ i, ContDiffOn ℝ 1 (G i).height (ball 0 (G i).radius) ∧
      ∀ x ∈ closedBall 0 ((G i).radius/2), ∀ y ∈ closedBall 0 ((G i).radius/2),
        ∀ t : ℝ, dist x y ≤ t →
        t + ‖fderiv ℝ (G i).height x - fderiv ℝ (G i).height y‖ ≤ μ t

theorem theorem_10_2_C1 (hd : 2 ≤ d)
    (hb : Bornology.IsBounded (Ω : Set (E d))) (hn : (Ω : Set (E d)).Nonempty)
    (h : HasOneSidedRegularBoundary (Ω : Set (E d)) 1) :
    ∃ (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy) (μ : ℝ → ℝ),
      Monotone μ ∧ Tendsto μ (𝓝[>] 0) (𝓝 0) ∧ (∀ t, 0 < t → t ≤ μ t) ∧
      GraphModulus Ω μ ∧ InnerRows hd (fun t => t * μ t) P Q := by
  classical
  let S := frontier (Ω : Set (E d))
  choose G hg using fun i : S => h i.val i.property
  let U := fun i : S => ball i.val ((G i).radius/2)
  have hc : IsCompact S := hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have cov : S ⊆ ⋃ i, U i := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (G ⟨z,hz⟩).radius_pos)⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ => isOpen_ball) cov
  let K : ↥s → Set (E d) := fun i => closedBall 0 ((G i.val).radius/2)
  let f := fun i : ↥s => (G i.val).height
  have hk : ∀ i, IsCompact (K i) := fun _ => isCompact_closedBall _ _
  have hf (i) (x) (hx : x ∈ K i) : ContDiffAt ℝ 1 (f i) x :=
    (hg i.val).contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball
      (half_lt_self (G i.val).radius_pos) hx))
  let σ := fun t => t + sSup (variations K f t)
  have hm : Monotone σ := by
    intro a b hab
    apply add_le_add hab
    apply Real.sSup_le _ (oscillation_nonneg K f b)
    rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
    exact le_csSup (variations_bounded K f hk hf b) ⟨i,x,hx,y,hy,hxy.trans hab,rfl⟩
  have ht : Tendsto σ (𝓝 (0:ℝ)) (𝓝 0) := by
    simpa only [σ,id_eq,zero_add] using
      (tendsto_id (α := ℝ) (x := 𝓝 0)).add (oscillation_tends_zero K f hk hf)
  obtain ⟨P,Q,μ,h1,h2,h3,h4,h5⟩ := inner_C1 hd hb hn h σ hm (ht.mono_left nhdsWithin_le_nhds)
  refine ⟨P,Q,μ,h1,h2,h3,⟨s,fun i => G i.val,?_,?_⟩,h5⟩
  · intro z hz
    obtain ⟨i,hi,hz'⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hz'⟩
  intro i
  refine ⟨hg i.val,?_⟩
  intro x hx y hy t hxy
  exact (add_le_add le_rfl (le_csSup (variations_bounded K f hk hf t)
    ⟨i,x,hx,y,hy,hxy,rfl⟩)).trans (h4 t)
end RitzPk.V09Audit
end
