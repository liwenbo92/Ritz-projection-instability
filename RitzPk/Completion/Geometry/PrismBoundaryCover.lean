import RitzPk.Completion.Geometry.PrismLipCover
import RitzPk.Completion.Geometry.SurfaceLipCharts

/-!
# Uniform Lipschitz estimate for a finite cover of a moving frontier

The pieces may have arbitrarily complicated intersections with a graph.
On its convex parameter ball, distance to the second endpoint is a
continuous selection of finitely many scalar Lipschitz extensions.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Prism
open RitzMain.Analysis.Sobolev RitzMain.Geometry Metric Set SurfaceChart
open scoped NNReal

variable {d : ℕ}

/-- A near pair only uses one of the uniform charts, taken at the first
endpoint. No positive distance between different cells is required. -/
theorem boundary_chart_pair {D : TopologicalSpace.Opens (E d)} {x y : E d}
    (H : BoundaryGraph (D : Set (E d)) x) {M K : ℝ≥0} (hH : LipschitzWith M H.height)
    (hy : y ∈ frontier (D : Set (E d)))
    (hxy : dist x y < H.radius / (graphParameterFactor M : ℝ))
    {ι : Type*} [Finite ι] (cells : ι → Set (E d)) (g : E d → E d)
    (hclosed : ∀ i, IsClosed (cells i))
    (hcover : frontier (D : Set (E d)) ⊆ ⋃ i, cells i)
    (hK : ∀ i, LipschitzOnWith K g (cells i)) :
    dist (g x) (g y) ≤ (↑(K * graphParameterFactor M) : ℝ) * dist x y := by
  let A := graphParameterFactor M
  have hA : (1 : ℝ) ≤ (A : ℝ) := one_le_graphParameterFactor M
  have hAp : 0 < (A : ℝ) := zero_lt_one.trans_le hA
  let δ := H.radius / (A : ℝ)
  have hδ : 0 < δ := div_pos H.radius_pos hAp
  let T := ball (0 : tangentSubspace H.axis) δ
  have hφ : LipschitzWith A (param H) := param_lip H hH
  have hT : MapsTo (param H) T (frontier (D : Set (E d))) := by
    intro v hv
    apply param_frontier H hH
    rw [mem_ball]
    have hv' : dist v 0 < H.radius / (A : ℝ) := hv
    calc
      dist (param H v) x = dist (param H v) (param H 0) := by rw [param_zero]
      _ ≤ (A : ℝ)*dist v 0 := hφ.dist_le_mul _ _
      _ < H.radius := by rw [mul_comm]; exact (lt_div_iff₀ hAp).mp hv'
  let u := tangentProjection H.axis H.axis_unit (y-x)
  have hu : dist 0 u ≤ dist x y := by
    rw [dist_zero_left,dist_comm x y,dist_eq_norm]
    exact tangentProjection_norm_le H.axis H.axis_unit (y-x)
  have huT : u ∈ T := by
    change u ∈ ball 0 δ
    rw [mem_ball,dist_comm]
    exact hu.trans_lt hxy
  have hpu : param H u = y := by
    have hyball : y ∈ ball x H.radius := by
      rw [mem_ball,dist_comm]
      exact hxy.trans_le (div_le_self H.radius_pos.le hA)
    have he := (H.frontier_iff_eq D.isOpen hH hyball).mp hy
    change x+tangentPart H.axis (y-x)+H.height (tangentPart H.axis (y-x)) • H.axis = y
    rw [← he]
    unfold tangentPart
    abel
  let P := fun i => param H ⁻¹' cells i
  have hP (i : ι) : IsClosed (P i) := (hclosed i).preimage hφ.continuous
  have hloc (i : ι) : LipschitzOnWith (K*A) (g ∘ param H) (P i) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro v hv w hw
    rw [NNReal.coe_mul,mul_assoc]
    exact ((hK i).dist_le_mul (param H v) hv (param H w) hw).trans
      (mul_le_mul_of_nonneg_left (hφ.dist_le_mul v w) K.coe_nonneg)
  have hsel : T ⊆ ⋃ i, P i := by
    intro v hv
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (hT hv))
    exact mem_iUnion.mpr ⟨i,hi⟩
  have hpaste : LipschitzOnWith (K*A) (g ∘ param H) T :=
    lipschitzOnWith_of_convex_closed_cover P (g ∘ param H)
      (convex_ball _ _) hP hsel hloc
  have hb := hpaste.dist_le_mul 0 (mem_ball_self hδ) u huT
  rw [Function.comp_apply,Function.comp_apply,param_zero,hpu] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hu (K*A).coe_nonneg)

/-- The same constant applies to every open set, scale and finite cover
with the specified chart, slope and displacement budgets. -/
theorem boundary_lip_cover (R : ℝ) (hR : 0 < R) (M L B : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {H : ℝ≥0}, H ≤ 1 → ∀ {U : Set (E d)}, IsOpen U →
      HasUniformLipschitzBoundary U R M →
      ∀ {ι : Type*} [Finite ι] (cells : ι → Set (E d)) (g : E d → E d),
      (∀ i, IsClosed (cells i)) → (frontier U ⊆ ⋃ i, cells i) →
      (∀ i, LipschitzOnWith (L * H) g (cells i)) →
      (∀ x ∈ frontier U, ‖g x‖ ≤ (↑(B * H ^ 2) : ℝ)) →
      LipschitzOnWith (C * H) g (frontier U) := by
  let A := graphParameterFactor M
  have hAp : 0 < (A : ℝ) := zero_lt_one.trans_le (one_le_graphParameterFactor M)
  let δ : ℝ≥0 := ⟨R / (A : ℝ),(div_pos hR hAp).le⟩
  have hδ : 0 < δ := div_pos hR hAp
  let C := max (L * A) (2 * B / δ)
  refine ⟨C,?_⟩
  intro H hH U hU hcharts ι inst cells g hclosed hcover hK hsup
  have hnear (x : E d) (hx : x ∈ frontier U) (y : E d) (hy : y ∈ frontier U)
      (hxy : dist x y < (δ : ℝ)) :
      dist (g x) (g y) ≤ (↑((L * H) * A) : ℝ) * dist x y := by
    obtain ⟨G,hGR,hG⟩ := hcharts.2 x hx
    rw [← hGR] at hG
    obtain ⟨J,hJG,hJ⟩ := SecantAmbient.extend_graph G hG
    refine boundary_chart_pair (D := ⟨U,hU⟩) J hJ hy ?_ cells g hclosed hcover hK
    rw [hJG,hGR]
    exact hxy
  have hLip := lipschitzOnWith_of_near_dist_of_norm_bound
    (K := (L * H) * A) (B := B * H ^ 2) hδ hnear hsup
  apply hLip.weaken
  apply max_le
  · calc
      (L * H) * A = (L * A) * H := by ring
      _ ≤ C * H := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hHH : H * H ≤ H := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hH (by positivity)
    calc
      2 * (B * H ^ 2) / δ = (2 * B / δ) * (H * H) := by
        simp only [div_eq_mul_inv]
        ring
      _ ≤ (2 * B / δ) * H := mul_le_mul_of_nonneg_left hHH (by positivity)
      _ ≤ C * H := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end RitzPk.Completion.Geometry.Prism
