import RitzPk.ChartCones

/-!
# Compactness of a single chart direction

The exhaustion only needs eventual membership of every interior point.
There is no monotonicity requirement on the approximating sets.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.ChartLimit
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric InnerProductSpace Filter
open scoped NNReal Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {z n x y : E d} {r : ℝ} {L : ℝ≥0}

variable {D : ℕ → Set (E d)}

def Descent (U : Set (E d)) (z : E d) (r : ℝ) (n : E d) (L : ℝ≥0) : Prop :=
  ∀ x ∈ ball z r, ∀ y ∈ ball z r, x ∈ U → Above n L x y → y ∈ U

theorem eventual_axes (hD : ∀ᶠ j in atTop, D j ⊆ (Ω : Set (E d)))
    (hfill : ∀ x ∈ Ω, ∀ᶠ j in atTop, x ∈ D j)
    (hchart : ∀ᶠ j in atTop, HasUniformLipschitzBoundary (D j) r L)
    (hz : z ∈ frontier (Ω : Set (E d))) (hr : 0 < r) :
    ∀ᶠ j in atTop, ∃ n, ‖n‖ = 1 ∧ Descent (D j) z (r/2) n L := by
  have hzo : z ∉ Ω := by
    rw [Ω.isOpen.frontier_eq] at hz
    exact hz.2
  obtain ⟨w,hw,hclose⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hz)
    (r/2) (half_pos hr)
  filter_upwards [hD,hchart,hfill w hw] with j hj hc hd
  obtain ⟨a,ha,haz⟩ := nearby_boundary hd (fun he => hzo (hj he)) (by rwa [dist_comm])
  obtain ⟨G,he,hG⟩ := hc.2 a ha
  exact ⟨G.axis,G.axis_unit,graph_axis haz G he hG⟩

theorem limit_axis (hD : ∀ᶠ j in atTop, D j ⊆ (Ω : Set (E d)))
    (hfill : ∀ x ∈ Ω, ∀ᶠ j in atTop, x ∈ D j)
    (haxes : ∀ᶠ j in atTop, ∃ n, ‖n‖ = 1 ∧ Descent (D j) z r n L) :
    ∃ n, ‖n‖ = 1 ∧ Descent (Ω : Set (E d)) z r n L := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 haxes
  choose a ha hdown using (fun j : ℕ => hN (j+N) (by omega))
  have hmem (j : ℕ) : a j ∈ sphere (0 : E d) 1 := by
    simpa only [mem_sphere,dist_zero_right] using ha j
  obtain ⟨n,hn,σ,hσ,hl⟩ := (isCompact_sphere (0 : E d) 1).tendsto_subseq hmem
  refine ⟨n,by simpa only [mem_sphere,dist_zero_right] using hn,?_⟩
  intro x hx y hy hw hxy
  have htop : Tendsto (fun j => σ j + N) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_add_right _ _) hσ.tendsto_atTop
  have hc : ∀ᶠ j in atTop, Above (a (σ j)) L x y :=
    hl.eventually (above_open_axis.mem_nhds hxy)
  obtain ⟨j,hj,hxj,hcj⟩ := ((htop.eventually hD).and ((htop.eventually (hfill x hw)).and hc)).exists
  exact hj (hdown (σ j) x hx y hy hxj hcj)

theorem Descent.from_closure {U : Set (E d)} (h : Descent U z r n L)
    (hx : x ∈ ball z r) (hy : y ∈ ball z r)
    (hw : x ∈ closure U) (hxy : Above n L x y) : y ∈ U := by
  obtain ⟨v,hv,hv',hv''⟩ := ((mem_closure_iff_frequently.mp hw).and_eventually
    ((isOpen_ball.eventually_mem hx).and (above_open_first.eventually_mem hxy))).exists
  exact h v hv' y hy hv hv''

end RitzPk.ChartLimit
