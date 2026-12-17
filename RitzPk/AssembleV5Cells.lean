import RitzPk.WeightV5Solution
import RitzPk.JetV5Rate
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

theorem inside_cell (s : T) : ∀ᵐ x ∂volume.restrict (cell s), x ∈ interior (cell s) := by
  rw [convex_restrictVolume_eq_interior (cell s) (convex_convexHull ℝ _)]
  exact ae_restrict_mem isOpen_interior.measurableSet

theorem on_cell (s : T) {Q : V → Prop} (h : ∀ᵐ x ∂μ, Q x) :
    ∀ᵐ x ∂volume.restrict (cell s), Q x := by
  rw [ae_restrict_iff' Ω.isOpen.measurableSet] at h
  filter_upwards [ae_restrict_of_ae h,inside_cell M s] with x hx hi
  exact hx (M.interior_fit s hi)

theorem cell_indicator (s : T) (f : V → ℝ) :
    (∫ x in (Ω : Set V), (cell s).indicator f x) = ∫ x in cell s, f x := by
  rw [integral_indicator (simplicialTopCellHull_measurableSet _ s),
    Measure.restrict_restrict (simplicialTopCellHull_measurableSet _ s)]
  have he : (cell s ∩ (Ω : Set V) : Set V) =ᵐ[volume] cell s := by
    filter_upwards [(ae_restrict_iff' (simplicialTopCellHull_measurableSet _ s)).mp
      (inside_cell M s)] with x hx
    exact propext ⟨fun h => h.1,fun h => ⟨h,M.interior_fit s (hx h)⟩⟩
  rw [Measure.restrict_congr_set he]

theorem cell_sum [Fintype T] (hf : IntegrableOn f (Ω : Set V)) :
    (∫ x in (Ω : Set V), f x) = ∑ s : T, ∫ x in cell s, f x := by
  let g := (Ω : Set V).indicator f
  have hi : Integrable g := hf.integrable_indicator Ω.isOpen.measurableSet
  have he := integral_physicalTopCellUnion M.complex id Function.injective_id hi
  have he' : (∫ x in ⋃ s : T, cell s, g x) = ∫ x in (Ω : Set V), f x := by
    rw [← integral_indicator Ω.isOpen.measurableSet]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    exact indicator_of_notMem (fun ho => hx (simplicialTopCellHull_cover Ω M.complex M.finite_faces
      M.carrier_eq ho)) _
  refine he'.symm.trans (he.trans ?_)
  apply Finset.sum_congr rfl
  intro s _
  apply integral_congr_ae
  filter_upwards [inside_cell M s] with x hx
  exact indicator_of_mem (M.interior_fit s hx) _

theorem grad_cell {u : H01 Ω} {v : F} {f₀ : V → ℝ}
    (s : T) (hg : H01_gradient Ω u =ᵐ[volume.restrict (cell s)] gradient f)
    (hi : EqOn (rep hΩ M v) (physicalCellNodalAffine M.complex f₀ s) (cell s))
    (he : EqOn f₀ f (cell s)) (hf : ContDiff ℝ ∞ f) (hk : M.ShapeBound κ) :
    (∫ x in cell s, ‖H01_gradient Ω (u-v.val) x‖^2) ≤
      27*κ^2*diam (cell s)^2 * ∫ x in cell s, hsquare f x := by
  let b := physicalTopCellBasis M.complex s
  have ht : convexHull ℝ (Set.range b) = cell s := by rw [range_physicalTopCellBasis]; rfl
  have hn : f₀ ∘ b = f ∘ b :=
    funext fun i => he (ht ▸ subset_convexHull ℝ _ (mem_range_self i))
  have he' : EqOn (rep hΩ M v) (physicalCellNodalAffine M.complex f s) (cell s) := by
    change EqOn _ (nodal b (f ∘ b)) _
    rw [← hn]
    exact hi
  have hd := derivative_fit b hf (κ:=κ) (by rw [ht]; exact (hk s).1)
    (by rw [ht]; exact (hk s).2)
  rw [ht] at hd
  norm_num only [Fintype.card_fin] at hd
  refine le_trans (le_of_eq ?_) hd
  rw [map_sub]
  apply integral_congr_ae
  filter_upwards [inside_cell M s,hg,ae_restrict_of_ae (rep_grad hΩ M v),
    ae_restrict_of_ae (Lp.coeFn_sub (H01_gradient Ω u) (H01_gradient Ω v.val))]
    with x hx hu hv hs
  rw [hs,Pi.sub_apply,hu,hv,interior_grad M hΩ v s he' hx]
  rfl

end Assembly

end RitzPk.PlanarV5.Regular
