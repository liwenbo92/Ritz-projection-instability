import RitzPk.AssembleV5Cells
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

theorem grad_int (u : H01 Ω) :
    IntegrableOn (fun x => ‖H01_gradient Ω u x‖^2) (Ω : Set V) :=
  (Lp.memLp (H01_gradient Ω u)).norm.integrable_sq.integrableOn

include hΩ in
theorem grad_approx (hk : M.ShapeBound κ) (s : SmoothData Ω) :
    ∃ v : F, ‖H01_gradient Ω (s.u-v.val)‖^2 ≤
      27*κ^2*H^2 * ∫ x in (Ω : Set V), hsquare s.f x := by
  obtain ⟨v,_,he,_⟩ := nodal_space hΩ M s.f (fun x hx => s.trace x hx.1
    (fun ho => hx.2 (Ω.isOpen.interior_eq.symm ▸ ho)))
  letI : Fintype T := (simplicialTopCells_finite _ M.finite_faces).fintype
  have hi : IntegrableOn (hsquare s.f) (Ω : Set V) :=
    ((hsquare_cont s.smooth).continuousOn.integrableOn_compact hΩ.isCompact_closure).mono_set
      subset_closure
  refine ⟨v,?_⟩
  rw [← gradient_sq,cell_sum M (grad_int _),cell_sum M hi,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  have hle : diam (cell t) ≤ H := by
    obtain ⟨x,hx⟩ := triangle_interior M t
    exact (M.maxDiameter_isGreatest ⟨x,M.interior_fit t hx⟩).2 (mem_range_self _)
  refine (grad_cell M hΩ t (on_cell M t s.grad) (he t) (fun _ _ => rfl) s.smooth hk).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ diam_nonneg hle 2) (by positivity)) (integral_nonneg (hsquare_nn _))

theorem best (u : H01 Ω) (v : F) : ‖H01_gradient Ω (u-R u)‖ ≤ ‖H01_gradient Ω (u-v.val)‖ := by
  let w : F := ⟨R u,(meshRitz_variational (by decide) Ω hΩ 1 M u).1⟩
  have h := CornerV5.orthogonal (by decide) hΩ M u (w-v)
  change inner ℝ (H01_gradient Ω (u-R u)) (H01_gradient Ω (R u-v.val)) = 0 at h
  have he := norm_add_sq_real (H01_gradient Ω (u-R u)) (H01_gradient Ω (R u-v.val))
  rw [← map_add,sub_add_sub_cancel,h] at he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith [sq_nonneg ‖H01_gradient Ω (R u-v.val)‖]

variable [Fintype ι] [Nonempty ι]
theorem ritz_approx (hs : P.Sides) (hk : M.ShapeBound κ) {u : H01 Ω} {g : Lp ℝ 2 μ}
    (hu : Solves u g) : ‖H01_gradient Ω (u-R u)‖ ≤ (Real.sqrt (27*κ^2*H^2))*‖g‖ := by
  obtain ⟨s,hr,hg,_⟩ := P.sequence hu
  let c := Real.sqrt (27*κ^2*H^2)
  have ha (n : ℕ) : ∃ v : F, ‖H01_gradient Ω ((s n).u-v.val)‖ ≤ c*‖(s n).rhs‖ := by
    obtain ⟨v,hv⟩ := grad_approx M hΩ hk (s n)
    refine ⟨v,le_of_sq_le_sq ?_ (by unfold c; positivity)⟩
    rw [mul_pow,show c^2 = 27*κ^2*H^2 by exact Real.sq_sqrt (by positivity),
      scalar_norm (s n).rhs_eq]
    exact hv.trans (mul_le_mul_of_nonneg_left
      (P.miranda hs (s n).smooth (s n).trace) (by positivity))
  have hlim := (tendsto_const_nhds (x:=H01_gradient Ω u) |>.sub hg).norm.add (hr.norm.const_mul c)
  have he : ‖H01_gradient Ω (u-R u)‖ ≤ ‖H01_gradient Ω u - H01_gradient Ω u‖ + c*‖-g‖ := by
    apply ge_of_tendsto hlim
    filter_upwards with n
    obtain ⟨v,hv⟩ := ha n
    refine (best M hΩ u v).trans ?_
    rw [← sub_add_sub_cancel u (s n).u v.val,map_add,map_sub (H01_gradient Ω) u]
    exact (norm_add_le _ _).trans (add_le_add_right hv _)
  simpa [c] using he

end Assembly

end RitzPk.PlanarV5.Regular
