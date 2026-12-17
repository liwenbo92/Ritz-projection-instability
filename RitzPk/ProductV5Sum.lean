import RitzPk.ProductV5Young
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

open RitzMain.Geometry AffineInterpolation CornerV5 LocalEnergy Completion Polygon
namespace Assembly
variable {ι : Type} (P : Polygon Ω ι) (M : BoundaryFittedMesh Ω)
variable (hΩ : Bornology.IsBounded (Ω : Set V)) {κ : ℝ}
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "R" => meshRitz (by decide) Ω hΩ 1 M
local notation "H" => M.maxDiameter
local notation "L" => (1+|Real.log M.minDiameter|)
local notation "μ" => volume.restrict (Ω : Set V)
local notation "Aff" => V →ᵃ[ℝ] ℝ

variable [Nonempty ι]

include P hΩ in
theorem weighted_pair (hk : M.ShapeBound κ) (s : SmoothData Ω) {z : V} (hz : z ∈ Ω)
    (w : F) (v : H01 Ω) (hv : H01_value Ω v =ᵐ[volume]
      fun x => ‖x-z‖^2 * H01_value Ω (s.u-w.val) x) :
    ∃ I : F, 8 * H01_dirichlet Ω (s.u-w.val) (v-I.val) ≤
      (∫ x in (Ω : Set V), cost M (s.u-w.val) z x) +
        55296*κ^2 * ∫ x in (Ω : Set V), density M s (s.u-w.val) z x := by
  obtain ⟨I,_,hi,_⟩ := nodal_space hΩ M (weight z * (s.f - rep hΩ M w)) (by
    intro x hx
    have ho : x ∉ Ω := fun h => hx.2 (Ω.isOpen.interior_eq.symm ▸ h)
    simp [s.trace x hx.1 ho,rep_zero P M hΩ w ho])
  letI : Fintype T := (simplicialTopCells_finite _ M.finite_faces).fintype
  refine ⟨I,?_⟩
  rw [H01_dirichlet_eq_setIntegral,cell_sum M (pair_int _ _),cell_sum M (cost_int M hΩ _ hz),
    cell_sum M (density_int M hΩ s _ z),Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro t _
  obtain ⟨b,hb,hb',hr⟩ := cell_weight M hΩ t z
  exact young M hΩ _ _ t hb hz (fun x hx => (hr x hx).2)
    (local_square M hΩ hk s w z v hv I t (hi t) hb' (fun x hx => (hr x hx).1))

include hΩ in
theorem density_eq (s : SmoothData Ω) (e : H01 Ω) (z : V) :
    (∫ x in (Ω : Set V), density M s e z x) =
      H^2*((∫ x in (Ω : Set V), ‖x-z‖^2 * hsquare s.f x) + ‖H01_gradient Ω e‖^2) +
      ‖H01_value Ω e‖^2 := by
  have hi : IntegrableOn (fun x => ‖x-z‖^2 * hsquare s.f x) (Ω : Set V) :=
    ((((continuous_id.sub continuous_const).norm.pow 2).mul (hsquare_cont s.smooth)).continuousOn.integrableOn_compact
      hΩ.isCompact_closure).mono_set subset_closure
  have hsum : IntegrableOn (fun x => ‖x-z‖^2 * hsquare s.f x + ‖H01_gradient Ω e x‖^2) (Ω : Set V) := hi.add (grad_int e)
  unfold density
  rw [integral_add (hsum.const_mul _)
    (Lp.memLp (H01_value Ω e)).integrable_sq.integrableOn,integral_const_mul,
    integral_add hi (grad_int e),value_sq,gradient_sq]

include P in
theorem smooth_moment (hk : M.ShapeBound κ) (s : SmoothData Ω) {z : V} (hz : z ∈ Ω) :
    let e := s.u - R s.u
    6 * moment e z ≤ 16 * ‖H01_value Ω e‖^2 + 3*H^2*‖H01_gradient Ω e‖^2 +
      55296*κ^2 * (H^2*((∫ x in (Ω : Set V), ‖x-z‖^2 * hsquare s.f x) +
        ‖H01_gradient Ω e‖^2) + ‖H01_value Ω e‖^2) := by
  obtain ⟨v,hv,_,he⟩ := weighted_error M hΩ z s.u
  let w : F := ⟨R s.u,(meshRitz_variational (by decide) Ω hΩ 1 M s.u).1⟩
  obtain ⟨I,hi⟩ := weighted_pair P M hΩ hk s hz w v hv
  rw [cost_eq M hΩ _ hz,density_eq M hΩ] at hi
  dsimp only [w] at hi
  dsimp only
  linarith only [he I,hi]

end Assembly

end RitzPk.PlanarV5.Regular
