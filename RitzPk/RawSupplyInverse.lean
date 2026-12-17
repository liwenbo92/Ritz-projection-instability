import RitzPk.RawSupplyJet

/-!
# Uniform forward, determinant and inverse bounds

One budget serves every small mesh with the stated jet coefficients
and the same normalized metric bound. In particular it does not depend
on the stage or the bounded open domain. Each diameter below is the
diameter of the actual physical cell.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev Completion Completion.Geometry Completion.Public
open Completion.Public.RegularPhysical Set Metric

variable {d q m : ℕ} {D : TopologicalSpace.Opens (E d)} {M : MappedMesh D}
  {L : ℝ} {C : ℕ → ℝ}

/-- The auxiliary transport and layer slots are unused here. The
initial inverse constant is used only at order one. -/
def base (hL : 0 < L) (C : ℕ → ℝ) : RegularGeometryConstants where
  metric := L
  transport := 1
  layer := 1
  forward j := L + max 0 (C j)
  inverse _ := L
  metric_pos := hL
  transport_pos := one_pos
  layer_pos := one_pos
  forward_pos _ := add_pos_of_pos_of_nonneg hL (le_max_left _ _)
  inverse_pos _ := hL

namespace Jets
variable (H : Jets M q L C)

def first (hd : 0 < d) : NormalizedRegularMaps (fun _ => H.mesh hd) 1 (base H.metric.1 C) :=
  first_bounds hd (fun _ => H.mesh hd) (base H.metric.1 C)
    (fun _ => H.chart_metric hd) (fun _ i => H.regular hd i 1)
    (fun _ i => H.inverseRegular hd i 1)
    (le_add_of_nonneg_right (le_max_left _ _)) le_rfl

def forwardMaps (hd : 0 < d) (m : ℕ) :
    ForwardMaps (fun _ => H.mesh hd) m (base H.metric.1 C) where
  first := H.first hd
  forwardRegular _ i := H.regular hd i m
  inverseRegular _ i := H.inverseRegular hd i m
  forwardBound := by
    intro r hr _ j i x hx
    rcases eq_or_lt_of_le hr with h1 | h2
    · subst r
      exact (H.first hd).forwardBound 1 le_rfl le_rfl j i x hx
    by_cases hq : r ≤ q
    · have hc : C r ≤ (base H.metric.1 C).forward r :=
        (le_max_right _ _).trans (le_add_of_nonneg_left H.metric.1.le)
      exact (H.higher_bound hd r h2 hq i x hx).trans
        (mul_le_mul_of_nonneg_right hc (pow_nonneg diam_nonneg _))
    · rw [H.above_degree hd r (lt_of_not_ge hq), norm_zero]
      exact mul_nonneg ((base H.metric.1 C).forward_pos r).le (pow_nonneg diam_nonneg _)

end Jets

/-- The full normalized package already includes h^(-r) inverse
bounds. The last field adds the sharper h^(-1) bound for all positive
orders up to the chosen order m. -/
structure Budget (hd : 0 < d) (q m : ℕ) (L : ℝ) (C : ℕ → ℝ) where
  constants : RegularGeometryConstants
  metric_eq : constants.metric = L
  normalized : ∀ {D : TopologicalSpace.Opens (E d)} {M : MappedMesh D}
    (H : Jets M q L C), NormalizedRegularMaps (fun _ => H.mesh hd) m constants
  sharp : ℕ → ℝ
  sharp_pos : ∀ j, 0 < sharp j
  inverse : ∀ {D : TopologicalSpace.Opens (E d)} {M : MappedMesh D}
    (H : Jets M q L C), ∀ r, 1 ≤ r → r ≤ m → ∀ i x, x ∈ (M.T i).cell →
      ‖iteratedFDeriv ℝ r ((H.mesh hd).T i).inverse x‖ ≤ sharp r / diam (M.T i).cell

/-- The inverse powers are proved from the supplied forward bounds.
No uniform norm of an inverse extension is an input. -/
theorem budget_exists (hd : 0 < d) (q : ℕ) (hm : 1 ≤ m) (hL : 0 < L) (C : ℕ → ℝ) :
    Nonempty (Budget hd q m L C) := by
  obtain ⟨I,hI⟩ := inverse_package hd hm (base hL C)
  let G := inverseBudget (base hL C) I
  let X {D : TopologicalSpace.Opens (E d)} {M : MappedMesh D} (H : Jets M q L C) :
      NormalizedRegularMaps (fun _ => H.mesh hd) m G :=
    (H.forwardMaps hd m).complete I (hI _ (H.forwardMaps hd m) (fun _ => H.small))
  obtain ⟨J,hJ,hj⟩ := sharpInverseBound hd G
  refine ⟨⟨G,rfl,fun H => X H,J,hJ,?_⟩⟩
  intro D M H r hr hm i x hx
  exact hj _ (X H) r hr hm 0 i x hx

namespace Budget
variable {hd : 0 < d} (B : Budget hd q m L C)
  (H : Jets M q L C)

include B in
theorem jacobian (i : Fin M.n) (x : E d) (hx : x ∈ (M.T i).refCell) :
    (diam (M.T i).cell / L)^d ≤
      |LinearMap.det (fderiv ℝ ((H.mesh hd).T i).forward x).toLinearMap| ∧
    |LinearMap.det (fderiv ℝ ((H.mesh hd).T i).forward x).toLinearMap| ≤
      (L * diam (M.T i).cell)^d := by
  have h := (B.normalized H).jacobian 0 i x hx
  rw [B.metric_eq] at h
  exact h

theorem forward_bound (r : ℕ) (hr : 1 ≤ r) (hm : r ≤ m) (i : Fin M.n)
    (x : E d) (hx : x ∈ (M.T i).refCell) :
    ‖iteratedFDeriv ℝ r ((H.mesh hd).T i).forward x‖ ≤
      B.constants.forward r * diam (M.T i).cell ^ r :=
  (B.normalized H).forwardBound r hr hm 0 i x hx

theorem inverse_bound (r : ℕ) (hr : 1 ≤ r) (hm : r ≤ m) (i : Fin M.n)
    (x : E d) (hx : x ∈ (M.T i).cell) :
    ‖iteratedFDeriv ℝ r ((H.mesh hd).T i).inverse x‖ ≤
      B.constants.inverse r * diam (M.T i).cell ^ (-(r : ℝ)) :=
  (B.normalized H).inverseBound r hr hm 0 i x hx

include H in
theorem original_inverse (r : ℕ) (hr : 1 ≤ r) (hm : r ≤ m) (i : Fin M.n)
    (x : E d) (hx : x ∈ interior (M.T i).cell) :
    ‖iteratedFDeriv ℝ r (M.T i).inverse x‖ ≤ B.sharp r / diam (M.T i).cell := by
  rw [← H.inverse_jet hd i hx]
  exact B.inverse H r hr hm i x (interior_subset hx)

end Budget
end RitzPk.RawSupply
