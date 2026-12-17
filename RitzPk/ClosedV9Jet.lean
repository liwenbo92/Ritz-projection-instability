import RitzPk.FlowV9Main
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Closed
open Completion.Geometry Set Filter
open scoped Topology NNReal ContDiff
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {α : ℝ} {S : Set X} {f : X → Y}

def Bound (α : ℝ) (f : X → Y) (S : Set X) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ C * dist x y ^ α

def Jet (n : ℕ) (α : ℝ) (f : X → Y) (S : Set X) :=
  (∀ x ∈ S, ContDiffAt ℝ n f x) ∧ Bound α (iteratedFDeriv ℝ n f) S

theorem zero : Jet 0 α f S ↔ (∀ x ∈ S, ContDiffAt ℝ 0 f x) ∧ Bound α f S := by
  unfold Jet Bound
  simp only [Nat.cast_zero,iteratedFDeriv_zero_eq_comp,Function.comp_apply,
    ← map_sub,LinearIsometryEquiv.norm_map]

theorem step : Jet (n+1) α f S ↔
    (∀ x ∈ S, ContDiffAt ℝ (↑(n+1 : ℕ)) f x) ∧ Jet n α (fderiv ℝ f) S := by
  have he : Bound α (iteratedFDeriv ℝ (n+1) f) S ↔
      Bound α (iteratedFDeriv ℝ n (fderiv ℝ f)) S := by
    unfold Bound
    have hs (y z : X) := (continuousMultilinearCurryRightEquiv' ℝ n X Y).symm.isometry.dist_eq
      (iteratedFDeriv ℝ n (fderiv ℝ f) y) (iteratedFDeriv ℝ n (fderiv ℝ f) z)
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,← dist_eq_norm,hs]
  exact ⟨fun h => ⟨h.1,fun x hx => HigherHolder.derivative (h.1 x hx),he.mp h.2⟩,
    fun h => ⟨h.1,he.mpr h.2.2⟩⟩

theorem Jet.congr {g : X → Y} (hf : Jet n α f S)
    (h : ∀ x ∈ S, g =ᶠ[𝓝 x] f) : Jet n α g S := by
  obtain ⟨C,hC,hb⟩ := hf.2
  refine ⟨fun x hx => (hf.1 x hx).congr_of_eventuallyEq (h x hx),C,hC,?_⟩
  intro x hx y hy
  rw [((h x hx).iteratedFDeriv ℝ n).eq_of_nhds,((h y hy).iteratedFDeriv ℝ n).eq_of_nhds]
  exact hb x hx y hy

theorem extra (ha : 0 < α) (hb : α ≤ 1) (hs : IsCompact S)
    (hf : ∀ x ∈ S, ContDiffAt ℝ (↑(n+1 : ℕ)) f x) : Jet n α f S := by
  have h (x) (hx : x ∈ S) := HigherHolder.extra ha hb (hf x hx)
  refine ⟨fun x hx => (h x hx).1,HolderGerm.on_compact ha hs ?_ (fun x hx => (h x hx).2)⟩
  exact fun x hx => ((h x hx).1.continuousAt_iteratedFDeriv le_rfl).continuousWithinAt

theorem lip (hs : IsCompact S) (hf : ∀ x ∈ S, ContDiffAt ℝ 1 f x) :
    ∃ L : ℝ≥0, LipschitzOnWith L f S := by
  have h : LocallyLipschitzOn S f := by
    intro x hx
    obtain ⟨L,U,hU,hL⟩ := (hf x hx).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩
  exact h.exists_lipschitzOnWith_of_compact hs

theorem Jet.image (hf : Jet n α f S) (hs : IsCompact S) : IsCompact (f '' S) :=
  hs.image_of_continuousOn fun x hx => (hf.1 x hx).continuousAt.continuousWithinAt
end RitzPk.FitV9.Closed
end
