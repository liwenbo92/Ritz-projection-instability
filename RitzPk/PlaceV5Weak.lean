import RitzPk.PlaceV5Recursion
import Mathlib.Tactic
import RitzPk.HatV5Trace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
open scoped RealInnerProductSpace
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
variable (M : BoundaryFittedMesh Ω)
local notation "T" => simplicialTopCells M.complex
local notation "K" => simplicialTopCellHull M.complex

open scoped Pointwise
variable (hΩ : Bornology.IsBounded (Ω : Set (E d)))

theorem gradient_trace (u : simplicialFullPk Ω 1 M.complex) :
    H01_gradient Ω u.val =ᵐ[volume.restrict Ω] grad M (rep hΩ M u) := by
  apply on_cells M
  intro s
  obtain ⟨p,hp⟩ := cell_affine hΩ M u s
  have he : p = physicalCellNodalAffine M.complex (rep hΩ M u) s :=
    ext_cell M s (fun x hx => (hp (subset_convexHull ℝ _ hx)).symm.trans
      (physicalCellNodalAffine_at_vertex _ _ _ hx).symm)
  obtain ⟨_,hv⟩ := (rep_exists M u hΩ).choose_spec
  have ha : H01_value Ω u.val =ᵐ[volume.restrict (K s)] p :=
    (hv.filter_mono (ae_mono Measure.restrict_le_self)).trans
      ((ae_restrict_iff' (simplicialTopCellHull_measurableSet _ s)).mpr
        (Eventually.of_forall (fun x hx => hp hx)))
  rw [he] at ha
  exact (H01_gradient_eq_affineRieszGradient_ae_on_convex Ω u.val (K s)
    (convex_convexHull ℝ _) _ ha).trans (grad_on M (rep hΩ M u) s).symm

theorem exterior_zero (hp : ∀ z ∈ Ω, ∀ j, 0 < z j)
    (u : simplicialFullPk Ω 1 M.complex) {x : E d} (hx : ¬∀ j, 0 < x j) :
    rep hΩ M u x = 0 := by
  obtain ⟨_,g,_,hl,_,hs,he,_⟩ :=
    Completion.Geometry.Host.exists_fullPk_compactRepresentative M hΩ u
  obtain ⟨hc,hv⟩ := (rep_exists M u hΩ).choose_spec
  have heq : rep hΩ M u = g := Measure.eq_of_ae_eq (hv.symm.trans he) hc hl.continuous
  rw [heq]
  push Not at hx
  obtain ⟨j,hj⟩ := hx
  have hsub : closure (Ω : Set (E d)) ⊆ {z | 0 ≤ z j} :=
    closure_minimal (fun z hz => (hp z hz j).le) (isClosed_le continuous_const (by fun_prop))
  let f := fun t : ℝ => x - t • EuclideanSpace.single j (1:ℝ)
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, g (f t) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    by_contra hn
    have ha : 0 ≤ f t j := hsub (hs (subset_tsupport g (show f t ∈ Function.support g from hn)))
    simp [f] at ha
    exact (show 0 < t from ht).not_ge (by linarith)
  have hf : Continuous (fun t => g (f t)) := hl.continuous.comp (by unfold f; fun_prop)
  have hh := tendsto_nhds_unique (hf.continuousWithinAt (s:=Set.Ioi 0) (x:=0))
    ((tendsto_const_nhds (x:=(0:ℝ))).congr' (Filter.EventuallyEq.symm h))
  simpa [f] using hh

theorem weak_stack {m : ℕ} (hm : 0 < m) {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32)
    (n : ℕ) {U : TopologicalSpace.Opens (E (m+2))}
    (N : BoundaryFittedMesh U) (hU : Bornology.IsBounded (U : Set (E (m+2))))
    {r : ℝ} (hr : 0 < r) (hi : included (fitted (stack m he hu n)) N r)
    (ho : r • (cavity m : Set (E (m+2))) ⊆ U)
    (hp : ∀ z ∈ U, ∀ j, 0 < z j) (u : simplicialFullPk U 1 N.complex) :
    (∫ x in r • (cavity m : Set (E (m+2))), ‖H01_gradient U u.val x‖^2) =
      r^m * (shellForm m he hu).chain ((1/16:ℝ)^m) (capEnergy m) n
        (fun i => rep hU N u (r • mark m i)) := by
  let w : E (m+2) → ℝ := fun z => rep hU N u (r • z)
  have hz : wallZero w := by
    intro z hn
    exact exterior_zero N hU hp u (fun h => hn fun j =>
      pos_of_mul_pos_right (show 0 < r*z j from h j) hr.le)
  have hg := (gradient_trace N hU u).filter_mono
    (ae_mono (Measure.restrict_mono ho (le_refl volume)))
  have hs := scaled_energy _ _ hr hi w (rep hU N u) (fun _ _ => rfl) (by omega)
  rw [stack_energy hm he hu n w hz,Nat.add_sub_cancel] at hs
  exact (integral_congr_ae (hg.mono fun x hx => by rw [hx])).trans hs

end RitzPk.CornerV5.Placing
