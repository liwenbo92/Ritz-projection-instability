import RitzPk.Completion.Core.InverseNeighborResidual

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open CoordinateNecessity Geometry.Host Public CompatibleNodal
open scoped Classical BigOperators NNReal ENNReal Distributions

variable {d : ℕ}

theorem exists_uniform_whole_cell_residual_gauge
    (hd : 2≤d) (k : ℕ) {r R L Q : ℝ}
    (hr : 0<r) (hR : 0<R) (hL : 0<L) (hQ : 1≤Q)
    (ε : ℝ) (hε : 0<ε) :
    ∃ B : ℝ,1≤B ∧ ∀ (Ω : TopologicalSpace.Opens (E d))
      (M : FixedRealization Ω) (t : Fin M.mesh.n),
      star M.mesh t⊆(Ω : Set (E d)) →
      (∀ i,VertexNeighbors M.mesh t i → r≤physicalInradius (M.mesh.T i).refCell ∧
        diam (M.mesh.T i).refCell≤R) →
      (∀ i,VertexNeighbors M.mesh t i → diam (M.mesh.T t).cell/Q≤diam (M.mesh.T i).cell) →
      (∀ i,VertexNeighbors M.mesh t i → ∀ᵐ x ∂volume.restrict (M.mesh.T i).cell,
        diam (M.mesh.T i).cell*‖fderiv ℝ (M.mesh.T i).inverse x‖≤L) →
      ∀ (u : (M.mesh.pkStage k).V) (C : ℝ≥0) (g : E d → ℝ)
        (p : Fin M.mesh.n → totalDegreeSpace d k),
      LipschitzWith C g →
      (H01_value Ω (show H01 Ω from u.val) : E d → ℝ) =ᵐ[volume] g →
      (∀ i,EqOn g (physicalPull (M.mesh.T i) (p i).val) (M.mesh.T i).cell) →
      (∀ i,H01_gradient Ω (show H01 Ω from u.val) =ᵐ[volume.restrict (M.mesh.T i).cell]
        gradient (physicalPull (M.mesh.T i) (p i).val)) →
      ∀ (a : Fin d) (q : ℝ),0≤q →
      (∫ x in star M.mesh t,‖fderiv ℝ (coordinateResidual g a) x‖^2)
        ≤(diam (M.mesh.T t).cell)^d*q^2 →
      ∃ c : ℝ,∀ x∈(M.mesh.T t).cell,
        |coordinateResidual g a x-c|≤diam (M.mesh.T t).cell*(ε+B*q) := by
  obtain ⟨D,hD,hgradient⟩ := exists_uniform_star_gradient_normalization hd k hr hR hL hQ
  let H := cutoffConstant d r L Q
  have hH : 0<H := zero_lt_one.trans_le (cutoffConstant_ge_one hr hL hQ)
  let ρ : ℝ := 1/(8*H)
  have hρ : 0<ρ := by dsimp only [ρ]; positivity
  obtain ⟨N,hcover⟩ := exists_uniform_internal_ball_cover (d:=d) ρ hρ
  let δ : ℝ := ε/((N:ℝ)+1)
  have hδ : 0<δ := by dsimp only [δ]; positivity
  let K : ℝ≥0 := ⟨D+1,by linarith⟩
  obtain ⟨A,hA,hball⟩ := exists_scaled_ball_residual_oscillation (d:=d) (2*ρ)
    (by positivity) K δ hδ
  have hA0 : 0≤A := zero_le_one.trans hA
  let B : ℝ := max 1 (((N:ℝ)+1)*(δ+A))
  refine ⟨B,le_max_left _ _,?_⟩
  intro Ω M t hinside href hsize hInv u C g p hg hv hmatch hp a q hq hE
  let h : ℝ := diam (M.mesh.T t).cell
  have hh : 0<h := Geometry.FixedChart.cell_diameter_pos (by omega) M.mesh t
  have hgrad := hgradient Ω M t href hsize hInv u C g p hg hmatch hp a q hq hE
  have hlocal (z : E d) (hz : z∈(M.mesh.T t).cell) :
      ∀ x∈closedBall z (2*(ρ*h)),∀ y∈closedBall z (2*(ρ*h)),
        |coordinateResidual g a x-coordinateResidual g a y|≤h*(δ+(δ+A)*q) := by
    have htube := whole_cell_tube M t hinside hr hL hQ hh
      (fun i hi => (href i hi).1) hsize hInv hz
    have hwide : ball z (3*ρ*h)⊆star M.mesh t := by
      intro x hx
      apply htube
      change dist x z≤h/(2*H)
      have he : 4*ρ*h=h/(2*H) := by dsimp only [ρ]; field_simp [hH.ne']; ring
      rw [← he]
      exact hx.le.trans (by nlinarith)
    have hclosed : closedBall z (2*ρ*h)⊆star M.mesh t :=
      (closedBall_subset_ball (by nlinarith : 2*ρ*h<3*ρ*h)).trans hwide
    have hgball : LipschitzOnWith (Real.toNNReal (D*(1+q))) g (closedBall z (2*ρ*h)) := by
      apply representative_lipschitzOn_closedBall (show H01 Ω from u.val) hg.continuous hv z
        (by nlinarith : 2*ρ*h<3*ρ*h)
      have he := hgrad.filter_mono (ae_mono (Measure.restrict_mono_set volume hwide))
      rw [Real.coe_toNNReal _ (mul_nonneg (zero_le_one.trans hD) (show 0 ≤ 1+q by linarith))]
      exact he
    have hLip : LipschitzOnWith (K*Real.toNNReal (1+q)) (coordinateResidual g a)
        (closedBall z ((2*ρ)*h)) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      have hgxy := hgball.dist_le_mul x hx y hy
      have hcxy := (coordinate_lipschitz a).dist_le_mul x y
      rw [Real.coe_toNNReal _ (mul_nonneg (zero_le_one.trans hD) (by linarith))] at hgxy
      have ht : dist (x a-g x) (y a-g y)≤dist (x a) (y a)+dist (g x) (g y) := by
        calc
          _=|(x a-y a)+(g y-g x)| := by rw [Real.dist_eq]; congr 1; ring
          _≤|x a-y a|+|g y-g x| := abs_add_le _ _
          _=_ := by rw [Real.dist_eq,Real.dist_eq,abs_sub_comm (g y) (g x)]
      simp only [NNReal.coe_one,one_mul] at hcxy
      change dist (x a-g x) (y a-g y)≤_
      rw [NNReal.coe_mul,Real.coe_toNNReal _ (by linarith : 0≤1+q)]
      change dist (x a-g x) (y a-g y)≤(D+1)*(1+q)*dist x y
      nlinarith [dist_nonneg (x:=x) (y:=y)]
    have hEball : (∫ w in closedBall z ((2*ρ)*h),
        ‖fderiv ℝ (coordinateResidual g a) w‖^2)≤h^d*q^2 := by
      have hi := lipschitz_derivative_sq_integrableOn_compact
        (coordinateResidual_lipschitz hg a) (star_compact M.mesh t)
      exact (integral_mono_measure (Measure.restrict_mono_set volume hclosed)
        (Eventually.of_forall (fun w => sq_nonneg (‖fderiv ℝ (coordinateResidual g a) w‖))) hi).trans hE
    simpa only [mul_assoc] using hball z h q hh hq (coordinateResidual g a) hLip hEball
  obtain ⟨s,hs,hsS,hsN,hscov⟩ := hcover (M.mesh.T t).cell (M.mesh.T t).compactCell
    ((M.mesh.interiorsNonempty t).mono interior_subset) h hh le_rfl
  have hbudget : 0≤h*(δ+(δ+A)*q) := by positivity
  obtain ⟨c,hc⟩ := whole_set_oscillation_of_ball_cover (M.mesh.T t).cell
    (physical_cell_preconnected M.mesh t) s hs (mul_pos hρ hh) hbudget hsS hscov
    (coordinateResidual g a) (fun z hz => hlocal z (hsS hz))
  refine ⟨c,?_⟩
  intro x hx
  calc
    _≤((s.card:ℝ)+1)*(h*(δ+(δ+A)*q)) := hc x hx
    _≤((N:ℝ)+1)*(h*(δ+(δ+A)*q)) :=
      mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr hsN) le_rfl) hbudget
    _=h*(ε+(((N:ℝ)+1)*(δ+A))*q) := by
      dsimp only [δ]
      field_simp [show (N:ℝ)+1≠0 by positivity]
    _≤h*(ε+B*q) := mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hq)) hh.le

end RitzPk.Completion.InverseNeighbor
